/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: CellDomain, OxMerge
module

public import LeanPool.Kepler.Text.Packing.Ox3q1h.WedgePrep

/-!
# 4-Cell Domain Bounds and Quarter-Cell Estimates (`Kepler.Text.Packing.Ox3q1h.CellDomain`)

Establishes edge-length and circumradius domain bounds for non-null 4-cells around
a spine (`MCELL4_DOMAIN`, `radius_le_circumradius_all`), matches dihedral angles
with `azim_mcell` (`c_4_azim_mcell_dih_y`), and proves the quarter-cell `gg_mcell`
bounds (`GG_MCELL_QUARTER`, `GG_MCELL_BETA`, `GG_MCELL_NONBETA`, `real_model_gamma_qu`).
-/

@[expose] public section

/-! ### Section: `CellDomain` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

private theorem p25rpi_mem6 {V : Set V3} {u0 u1 : V3} {f : ℕ → V3} {i : ℕ}
    (hp : Packing V) (hs : saturated V)
    (hcc4 : ccCell V [u0, u1, f i] = mcell4 V [u0, u1, f i, f (i + 1)])
    (hnull : ¬ nullSet (ccCell V [u0, u1, f i]))
    (hbar4 : barV V 3 [u0, u1, f i, f (i + 1)])
    {p q : V3} (hp4 : p ∈ ([u0, u1, f i, f (i + 1)].toFinset : Set V3))
    (hq4 : q ∈ ([u0, u1, f i, f (i + 1)].toFinset : Set V3)) (hpq : p ≠ q) :
    ({p, q} : Set V3) ∈ criticalEdgeX V (ccCell V [u0, u1, f i]) ↔ criticalEdgeY (dist p q) := by
  rw [critical_edgeX_critical_edge_y]
  refine ⟨fun h => h.2, fun hc => ⟨?_, hc⟩⟩
  rw [hcc4]
  refine (BumpP4.MCELL4_EDGE V _ p q hp hs (hcc4 ▸ hnull) hbar4).mpr ⟨hpq, ?_⟩
  rintro _ (rfl | rfl)
  · exact hp4
  · exact hq4

private theorem p25rpi_wtcount6_core (B : Set (Set V3)) (u0 u1 : V3) (f : ℕ → V3)
    (i : ℕ) (hB : B.Finite)
    (hE0 : ({u0, u1} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 u1))
    (hE1 : ({u0, f i} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 (f i)))
    (hE2 : ({u0, f (i + 1)} : Set V3) ∈ B ↔ criticalEdgeY (dist u0 (f (i + 1))))
    (hE3 : ({u1, f i} : Set V3) ∈ B ↔ criticalEdgeY (dist u1 (f i)))
    (hE4 : ({u1, f (i + 1)} : Set V3) ∈ B ↔ criticalEdgeY (dist u1 (f (i + 1))))
    (hE5 : ({f i, f (i + 1)} : Set V3) ∈ B ↔ criticalEdgeY (dist (f i) (f (i + 1))))
    (h01 : u0 ≠ u1) (h02 : u0 ≠ f i) (h03 : u0 ≠ f (i + 1))
    (h13 : u1 ≠ f i) (h14 : u1 ≠ f (i + 1)) (h34 : f i ≠ f (i + 1)) :
    Set.ncard (({{f i, f (i + 1)}, {u1, f (i + 1)}, {u1, f i},
      {u0, f (i + 1)}, {u0, f i}, {u0, u1}} : Set (Set V3)) ∩ B) =
      wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  classical
  have step : ∀ (e : Set V3) (S : Set (Set V3)), e ∉ S →
      (insert e S ∩ B).ncard = (if e ∈ B then 1 else 0) + (S ∩ B).ncard := fun e S he => by
    rw [CARD_INSERT_INTER e S B hB]; simp only [he, not_false_eq_true, and_true]
    split_ifs <;> omega
  have step1 : ({{u0, u1}} ∩ B).ncard = if ({u0, u1} : Set V3) ∈ B then 1 else 0 := by
    rw [show ({{u0, u1}} : Set (Set V3)) = insert {u0, u1} ∅ by ext; simp, step _ _ (by simp)]
    simp
  rw [step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h02, h03, h13, h14, h34]),
    step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h03, h13, h14, h34]),
    step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h02, h13, h14]),
    step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h02, h03, h14, h34]),
    step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h02, h13]),
    step1, hE0, hE1, hE2, hE3, hE4, hE5]
  unfold wtcount6Y wtcount3Y; split_ifs <;> omega

theorem critical_weight_wtcount6_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n)
    (h4 : cc_4 V u0 u1 f i) (_hcey : criticalEdgeY (dist u0 u1)) :
    criticalWeight V (ccCell V [u0, u1, f i]) =
      1 / (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))) := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, hleafA, hleafB, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hdA := LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA
  have hdB := LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB
  have ne_of_d2 : ∀ {a b : V3}, (2 : ℝ) ≤ dist a b → a ≠ b := fun h he => by
    rw [he, dist_self] at h; linarith
  have hu01 : u0 ≠ u1 := ne_of_d2 hdA.2.2.2.1
  have hu02 : u0 ≠ f i := ne_of_d2 hdA.2.2.1
  have hu03 : u0 ≠ f (i + 1) := ne_of_d2 hdB.2.2.1
  have hu13 : u1 ≠ f i := ne_of_d2 hdA.2.1
  have hu14 : u1 ≠ f (i + 1) := ne_of_d2 hdB.2.1
  have hu34 : f i ≠ f (i + 1) := LEAF_RANK_SUC_INJ V u0 u1 w0 n f i hp hs hr hnc hn
  let E6 : Set (Set V3) := {{f i, f (i + 1)}, {u1, f (i + 1)}, {u1, f i},
    {u0, f (i + 1)}, {u0, f i}, {u0, u1}}
  have hsub6 : criticalEdgeX V (ccCell V [u0, u1, f i]) ⊆ E6 := by
    rintro _ ⟨p, q, rfl, hEd, -, -⟩
    rw [hcc4, BumpP4.MCELL4_EDGE V _ p q hp hs (hcc4 ▸ hnull) hbar4] at hEd
    obtain ⟨hpq, hsub⟩ := hEd
    have hp4 : p = u0 ∨ p = u1 ∨ p = f i ∨ p = f (i + 1) := by simpa using hsub (by simp)
    have hq4 : q = u0 ∨ q = u1 ∨ q = f i ∨ q = f (i + 1) := by simpa using hsub (by simp)
    rcases hp4 with rfl | rfl | rfl | rfl <;> rcases hq4 with rfl | rfl | rfl | rfl <;>
      first | (simp [E6, Set.pair_eq_pair_iff]; done) | exact absurd rfl hpq
  have heq : criticalEdgeX V (ccCell V [u0, u1, f i]) =
      E6 ∩ criticalEdgeX V (ccCell V [u0, u1, f i]) := (Set.inter_eq_right.mpr hsub6).symm
  change 1 / ((criticalEdgeX V (ccCell V [u0, u1, f i])).ncard : ℝ) = _
  rw [heq]
  exact congrArg (fun x : ℕ => (1 : ℝ) / (x : ℝ))
    (p25rpi_wtcount6_core _ u0 u1 f i ((Set.toFinite E6).subset hsub6)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp) (by simp) hu01)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp) (by simp) hu02)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp) (by simp) hu03)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp) (by simp) hu13)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp) (by simp) hu14)
      (p25rpi_mem6 hp hs hcc4 hnull hbar4 (by simp) (by simp) hu34)
      hu01 hu02 hu03 hu13 hu14 hu34)

theorem c_4_azim_mcell_dih_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (h4 : cc_4 V u0 u1 f i) :
    azim_mcell V f u0 u1 i =
      dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  obtain ⟨-, -, -, -, hwsub, hcc4, hcolA, hcolB, -, -, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hreu : azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1)) :=
    LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr
  have hlt := MCELL4_AZIM_LT_PI V [u0, u1, f i, f (i + 1)] w0 n f i hp hs hr hbar4 hnc
    hn (hcc4 ▸ hnull) (hcc4 ▸ hwsub)
  rw [hreu, azim_dihv_same hcolA hcolB hlt]
  exact DIHV_EQ_DIH_Y_4PT_B u0 u1 (f i) (f (i + 1)) hcolA hcolB

theorem NOT_COPLANAR_IMP_CARD4_ALT (u0 u1 u2 u3 : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) :
    Set.ncard ({u0, u1, u2, u3} : Set V3) = 4 := by
  have cop3 : ∀ a b c : V3, ({u0, u1, u2, u3} : Set V3) = {a, b, c} → False :=
    fun a b c h => hnc (h ▸ coplanar_triple a b c)
  have h01 : u0 ≠ u1 := fun h => cop3 u0 u2 u3 (by subst h; ext; simp)
  have h02 : u0 ≠ u2 := fun h => cop3 u0 u1 u3 (by subst h; ext; simp; tauto)
  have h03 : u0 ≠ u3 := fun h => cop3 u0 u1 u2 (by subst h; ext; simp; tauto)
  have h12 : u1 ≠ u2 := fun h => cop3 u0 u1 u3 (by subst h; ext; simp)
  have h13 : u1 ≠ u3 := fun h => cop3 u0 u1 u2 (by subst h; ext; simp; tauto)
  have h23 : u2 ≠ u3 := fun h => cop3 u0 u1 u2 (by subst h; ext; simp)
  rw [Set.ncard_insert_of_notMem (by simp [h01, h02, h03]),
    Set.ncard_insert_of_notMem (by simp [h12, h13]),
    Set.ncard_insert_of_notMem (by simp [h23]), Set.ncard_singleton]

private theorem p25_mem_affSpan3 {a u v p : V3}
    (hp : (p - a : V3) ∈ Submodule.span ℝ ({u - a, v - a} : Set V3)) :
    p ∈ (affineSpan ℝ ({a, u, v} : Set V3) : Set V3) := by
  rw [show p = (p -ᵥ a) +ᵥ a from (vsub_vadd p a).symm]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan ℝ (by simp))
  rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (by simp : a ∈ ({a, u, v} : Set
    V3))]
  refine Submodule.span_mono ?_ hp
  rintro _ (rfl | rfl)
  · exact ⟨u, by simp, rfl⟩
  · exact ⟨v, by simp, rfl⟩

theorem p25_affdep4_coplanar {a b c d : V3}
    (h : affineDependent ({a, b, c, d} : Set V3)) :
    Coplanar ({a, b, c, d} : Set V3) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [show ({a, a, c, d} : Set V3) = {a, c, d} by ext; simp]; exact coplanar_triple a c d
  rcases eq_or_ne a c with rfl | hac
  · rw [show ({a, b, a, d} : Set V3) = {b, a, d} by ext; simp]; exact coplanar_triple b a d
  rcases eq_or_ne a d with rfl | had
  · rw [show ({a, b, c, a} : Set V3) = {b, c, a} by ext; simp]; exact coplanar_triple b c a
  have hdiff : ({a, b, c, d} : Set V3) \ {a} = {b, c, d} := by
    ext z; by_cases hz : z = a <;> simp [hz, hab, hac, had]
  rw [affineDependent,
    affineIndependent_set_iff_linearIndependent_vsub (k := ℝ) (by simp : a ∈ ({a, b, c, d} : Set
      V3)),
    hdiff, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at h
  by_cases hbb : (b - a : V3) ∈ Submodule.span ℝ ({c - a, d - a} : Set V3)
  · refine ⟨a, c, d, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact p25_mem_affSpan3 hbb
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
  by_cases hcc : (c - a : V3) ∈ Submodule.span ℝ ({b - a, d - a} : Set V3)
  · refine ⟨a, b, d, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p25_mem_affSpan3 hcc
    · exact mem_affineSpan ℝ (by simp)
  by_cases hdd : (d - a : V3) ∈ Submodule.span ℝ ({b - a, c - a} : Set V3)
  · refine ⟨a, b, c, ?_⟩; rintro _ (rfl | rfl | rfl | rfl)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact mem_affineSpan ℝ (by simp)
    · exact p25_mem_affSpan3 hdd
  exfalso
  have s1 : LinearIndepOn ℝ id ({d - a} : Set V3) := LinearIndepOn.singleton (sub_ne_zero.mpr
    had.symm)
  have s2 : LinearIndepOn ℝ id ({c - a, d - a} : Set V3) :=
    LinearIndepOn.id_insert s1 fun hm => hcc (Submodule.span_mono (Set.subset_insert _ _) hm)
  exact h (LinearIndepOn.id_insert s2 hbb)

theorem radius_le_circumradius (u0 u1 u2 u3 : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) :
    dist u0 u1 ≤ 2 * radV {u0, u1, u2, u3} := by
  have haff : ¬ affineDependent ({u0, u1, u2, u3} : Set V3) := fun hd => hnc (p25_affdep4_coplanar
    hd)
  have htri := dist_triangle u0 (circumcenter ({u0, u1, u2, u3} : Set V3)) u1
  rw [dist_comm u0 (circumcenter _), ← OAPVION2_concl _ haff u0 (by simp),
    ← OAPVION2_concl _ haff u1 (by simp)] at htri
  linarith

theorem radius_le_circumradius_all (u0 u1 u2 u3 : V3)
    (hnc : ¬ Coplanar ({u0, u1, u2, u3} : Set V3)) :
    dist u0 u1 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u0 u2 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u0 u3 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u1 u2 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u1 u3 ≤ 2 * radV {u0, u1, u2, u3} ∧
      dist u2 u3 ≤ 2 * radV {u0, u1, u2, u3} := by
  have hperm : ∀ p q r s : V3, ({p, q, r, s} : Set V3) = {u0, u1, u2, u3} →
      dist p q ≤ 2 * radV {u0, u1, u2, u3} := fun p q r s he => by
    have hkey := radius_le_circumradius p q r s (he ▸ hnc); rwa [he] at hkey
  refine ⟨hperm u0 u1 u2 u3 rfl, hperm u0 u2 u1 u3 ?_, hperm u0 u3 u1 u2 ?_,
    hperm u1 u2 u0 u3 ?_, hperm u1 u3 u0 u2 ?_, hperm u2 u3 u0 u1 ?_⟩ <;>
    (ext; simp; tauto)

theorem MCELL4_DOMAIN (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (h4 : cc_4 V u0 u1 f i) :
    2 * hminus ≤ dist u0 u1 ∧ dist u0 u1 ≤ 2 * hplus ∧
      2 ≤ dist u0 (f i) ∧ dist u0 (f i) < 2 * Real.sqrt 2 ∧
      2 ≤ dist u0 (f (i + 1)) ∧ dist u0 (f (i + 1)) < 2 * Real.sqrt 2 ∧
      2 ≤ dist (f i) (f (i + 1)) ∧ dist (f i) (f (i + 1)) < 2 * Real.sqrt 2 ∧
      2 ≤ dist u1 (f i) ∧ dist u1 (f i) < 2 * Real.sqrt 2 ∧
      2 ≤ dist u1 (f (i + 1)) ∧ dist u1 (f (i + 1)) < 2 * Real.sqrt 2 ∧
      rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) < 2 ∧
      0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  obtain ⟨-, hhl4, -, hncop, -, -, -, -, -, -, -, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  obtain ⟨-, hd02, hd03, hd12, hd13, hd23⟩ :=
    p25m_card4_ne (NOT_COPLANAR_IMP_CARD4_ALT u0 u1 (f i) (f (i + 1)) hncop)
  have hset4 := BARV3_SET_OF_LIST4 V [u0, u1, f i, f (i + 1)] hp hbar4
  have hsub := BARV_SUBSET V 3 [u0, u1, f i, f (i + 1)] hbar4
  have hge2 : ∀ p q : V3, p ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
      q ∈ ({u0, u1, f i, f (i + 1)} : Set V3) → p ≠ q → 2 ≤ dist p q :=
    fun p q hp1 hp2 hne => hp.dist_ge_two (hsub (hset4 ▸ hp1)) (hsub (hset4 ▸ hp2)) hne
  have hrad : radV ({u0, u1, f i, f (i + 1)} : Set V3) < Real.sqrt 2 := hset4 ▸ hhl4
  have haff : ¬ affineDependent ({u0, u1, f i, f (i + 1)} : Set V3) := fun hd => hncop
    (p25_affdep4_coplanar hd)
  have hnn0 : 0 ≤ radV ({u0, u1, f i, f (i + 1)} : Set V3) := by
    rw [OAPVION2_concl _ haff u0 (by simp)]; exact dist_nonneg
  have h6 := radius_le_circumradius_all u0 u1 (f i) (f (i + 1)) hncop
  refine ⟨hcey.1, hcey.2,
    hge2 u0 (f i) (by simp) (by simp) hd02, by linarith [h6.2.1],
    hge2 u0 (f (i + 1)) (by simp) (by simp) hd03, by linarith [h6.2.2.1],
    hge2 (f i) (f (i + 1)) (by simp) (by simp) hd23, by linarith [h6.2.2.2.2.2],
    hge2 u1 (f i) (by simp) (by simp) hd12, by linarith [h6.2.2.2.1],
    hge2 u1 (f (i + 1)) (by simp) (by simp) hd13, by linarith [h6.2.2.2.2.1], ?_,
    (coplanar_delta_y u0 u1 (f i) (f (i + 1))).mp hncop⟩
  have hG := GDRQXLGv3 u0 u1 (f i) (f (i + 1)) hncop
  simp only [pow_two] at hG
  change rad2XP25 _ _ _ _ _ _ < 2
  rw [← hG, ← pow_two]
  have hsq := (sq_lt_sq₀ hnn0 (Real.sqrt_nonneg 2)).mpr hrad
  rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq

theorem real_model_azim_c4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i → azim_mcell V f u0 u1 i < 2.8 := by
  intro i h4
  have hbox := MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
  have hle8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := fun _ hq => by
    rw [mi_sqrt8_eq]; exact hq.le
  exact proj_bank_BIXPCGW6652007036a2 hnl _ _ _ _ _ _ hbox.1 hbox.2.1 hbox.2.2.1
    (hle8 _ hbox.2.2.2.1) hbox.2.2.2.2.1 (hle8 _ hbox.2.2.2.2.2.1)
    hbox.2.2.2.2.2.2.1 (hle8 _ hbox.2.2.2.2.2.2.2.1)
    hbox.2.2.2.2.2.2.2.2.2.2.1 (hle8 _ hbox.2.2.2.2.2.2.2.2.2.2.2.1)
    hbox.2.2.2.2.2.2.2.2.1 (hle8 _ hbox.2.2.2.2.2.2.2.2.2.1)

theorem gammaX_gamma4fgcy_ALT (V : Set V3) (X : Set V3) (u0 u1 u2 u3 : V3)
    (hs : saturated V) (hp : Packing V) (hb : barV V 3 [u0, u1, u2, u3])
    (hX : X = mcell4 V [u0, u1, u2, u3]) (hn : ¬ nullSet X) :
    gammaX V X lmfun =
      gamma4fgcyP25 (dist u0 u1) (dist u0 u2) (dist u0 u3) (dist u2 u3)
        (dist u1 u3) (dist u1 u2) lmfun :=
  (gammaX_gamm4fgcy (V := V) (X := X) (ul := [u0, u1, u2, u3]) (u0 := u0) (u1 := u1) (u2 := u2)
    (u3 := u3) (i := 4) (y1 := dist u0 u1) (y2 := dist u0 u2) (y3 := dist u0 u3)
    (y4 := dist u2 u3) (y5 := dist u1 u3) (y6 := dist u1 u2)
    hs hp hb (by omega) hX hn rfl rfl rfl rfl rfl rfl rfl).2

theorem GG_MCELL_QUARTER (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hd1 : dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)
    (hd2 : dist u0 (f (i + 1)) < 2 * hminus) (hd3 : dist u1 (f (i + 1)) < 2 * hminus)
    (hd4 : dist (f i) (f (i + 1)) < 2 * hminus)
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, -, -, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 1 := by
    simp only [wtcount6Y, wtcount3Y, hcey, ↓reduceIte,
      show ¬ criticalEdgeY (dist u0 (f i)) from fun hc => not_lt.mpr hc.1 hd1.1,
      show ¬ criticalEdgeY (dist u0 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd2,
      show ¬ criticalEdgeY (dist (f i) (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd4,
      show ¬ criticalEdgeY (dist u1 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd3,
      show ¬ criticalEdgeY (dist u1 (f i)) from fun hc => not_lt.mpr hc.1 hd1.2]
  rw [cc_4_cc_cell V u0 u1 w0 n f i hp hs hper (LEAF_RANK_LEAF V u0 u1 w0 n f i hr) hr hnc hn h4,
    critical_weight_wtcount6_y V u0 u1 w0 n f i hp hs hr hnc hn h4 hcey, hwt,
    CC_4_BETA_BUMP_0 V u0 u1 w0 n f i hp hs hr hnc hn h4 (fun hc => not_lt.mpr hc.2.1.1 hd4),
    gammaX_gamma4fgcy_ALT V _ u0 u1 (f i) (f (i + 1)) hs hp hbar4 hcc4 hnull]
  norm_num

theorem GG_MCELL_BETA (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hd1 : dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus)
    (hd2 : dist u0 (f (i + 1)) < 2 * hminus) (hd3 : dist u1 (f (i + 1)) < 2 * hminus)
    (hcey' : criticalEdgeY (dist (f i) (f (i + 1))))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun / 2 +
        bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, -, -, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 2 := by
    simp only [wtcount6Y, wtcount3Y, hcey, hcey', ↓reduceIte,
      show ¬ criticalEdgeY (dist u0 (f i)) from fun hc => not_lt.mpr hc.1 hd1.1,
      show ¬ criticalEdgeY (dist u0 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd2,
      show ¬ criticalEdgeY (dist u1 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd3,
      show ¬ criticalEdgeY (dist u1 (f i)) from fun hc => not_lt.mpr hc.1 hd1.2]
  have hwb : betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) =
      bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := by
    rw [p25w3_betaBumpV1_cc4 V u0 u1 w0 n f i hp hs hr hnc hn h4]
    simp only [hcey, hcey', hd1.1, hd2, hd1.2, hd3, and_self, ↓reduceIte]
  rw [cc_4_cc_cell V u0 u1 w0 n f i hp hs hper (LEAF_RANK_LEAF V u0 u1 w0 n f i hr) hr hnc hn h4,
    critical_weight_wtcount6_y V u0 u1 w0 n f i hp hs hr hnc hn h4 hcey,
    gammaX_gamma4fgcy_ALT V _ u0 u1 (f i) (f (i + 1)) hs hp hbar4 hcc4 hnull, hwb, hwt]
  ring

theorem GG_MCELL_NONBETA (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hnot : ¬ ((dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
      criticalEdgeY (dist (f i) (f (i + 1)))))
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun /
        (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))) := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, -, -, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hwb : betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) = 0 := by
    rw [p25w3_betaBumpV1_cc4 V u0 u1 w0 n f i hp hs hr hnc hn h4]
    simp only [show ¬(criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) from
        fun ⟨_, h2, h3, h4', h5, h6⟩ => hnot ⟨⟨h3, h5⟩, h4', h6, h2⟩, ↓reduceIte]
  rw [cc_4_cc_cell V u0 u1 w0 n f i hp hs hper (LEAF_RANK_LEAF V u0 u1 w0 n f i hr) hr hnc hn h4,
    critical_weight_wtcount6_y V u0 u1 w0 n f i hp hs hr hnc hn h4 hcey,
    gammaX_gamma4fgcy_ALT V _ u0 u1 (f i) (f (i + 1)) hs hp hbar4 hcc4 hnull, hwb]
  ring

theorem GG_MCELL_GENERAL (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (h4 : cc_4 V u0 u1 f i)
    (hr : leaf_rank V [u0, u1] w0 n f) :
    gg_mcell V f u0 u1 i =
      gamma4fgcyP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) lmfun /
        (wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))) +
        beta_bumpA_yP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
          (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
  by_cases hfull : criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus
  · obtain ⟨hc1, hc4, hd02, hd03, hd16, hd15⟩ := hfull
    have hwt : wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 2 := by
      simp only [wtcount6Y, wtcount3Y, hc1, hc4, ↓reduceIte,
        show ¬ criticalEdgeY (dist u0 (f i)) from fun hc => not_lt.mpr hc.1 hd02,
        show ¬ criticalEdgeY (dist u0 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd03,
        show ¬ criticalEdgeY (dist u1 (f (i + 1))) from fun hc => not_lt.mpr hc.1 hd15,
        show ¬ criticalEdgeY (dist u1 (f i)) from fun hc => not_lt.mpr hc.1 hd16]
    have hb : beta_bumpA_yP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) =
        bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2) := by
      simp only [beta_bumpA_yP25, hc1, hd02, hd03, hc4, hd15, hd16, ↓reduceIte]; ring
    rw [GG_MCELL_BETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
      ⟨hd02, hd16⟩ hd03 hd15 hc4 hr, hwt, hb]; ring
  · rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
      (fun hc => hfull ⟨hcey, hc.2.2.2, hc.1.1, hc.2.1, hc.1.2, hc.2.2.1⟩) hr]
    have hb0 : beta_bumpA_yP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) = 0 := by
      simp only [beta_bumpA_yP25, hcey, ↓reduceIte]
      split_ifs with e2 e3 e4 e5 e6
      · exact absurd ⟨hcey, e4, e2, e3, e6, e5⟩ hfull
      all_goals ring
    rw [hb0, add_zero]

theorem real_model_gamma_qu (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus →
      -0.0057 ≤ gg_mcell V f u0 u1 i := by
  rintro i h4 ⟨⟨hd02, hd12⟩, hd03, hd13, hd23⟩
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr]
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  have hbank := proj_bank_BIXPCGW9455898160 hnl (dist u0 u1) (dist u0 (f i))
    (dist u0 (f (i + 1))) (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
    hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le hd23lo hd23.le hd13lo hd13.le hd12lo hd12.le
  change -0.0057 ≤ gamma4fgcy _ _ _ _ _ _ lmfun; linarith

theorem ETA_Y_POS_LE_ALT (u0 u1 u2 : V3) :
    0 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) :=
  Real.sqrt_nonneg _

theorem ETA_Y_LEMMA (u0 u1 u2 : V3) (r : ℝ) (hnc : ¬ Collinear3 u0 u1 u2)
    (hr : 0 < r) (hrl : r ≤ hl [u0, u1, u2]) :
    r ^ 2 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 := by
  have hset : ([u0, u1, u2].toFinset : Set V3) = {u0, u1, u2} := by ext; simp
  rw [← RADV_ETAY u0 u1 u2 hnc]
  exact (sq_le_sq₀ hr.le ((RADV_ETAY u0 u1 u2 hnc).symm ▸ ETA_Y_POS_LE_ALT u0 u1 u2)).mpr (hset ▸
    hrl)

theorem ETA_Y_LEMMA_ALT (u0 u1 u2 : V3) (r : ℝ) (hnc : ¬ Collinear3 u0 u1 u2)
    (hrl : hl [u0, u1, u2] ≤ r) :
    eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ^ 2 ≤ r ^ 2 := by
  have hset : ([u0, u1, u2].toFinset : Set V3) = {u0, u1, u2} := by ext; simp
  have hnn : 0 ≤ radV ({u0, u1, u2} : Set V3) := (RADV_ETAY u0 u1 u2 hnc).symm ▸ ETA_Y_POS_LE_ALT u0
    u1 u2
  have hrl' : radV ({u0, u1, u2} : Set V3) ≤ r := hset ▸ hrl
  rw [← RADV_ETAY u0 u1 u2 hnc]
  exact (sq_le_sq₀ hnn (hnn.trans hrl')).mpr hrl'

theorem real_model_fhbv2 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, (cc_4 V u0 u1 f i ∧
          (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) ∧
        ¬ (hl [u0, u1, f (i + 1)] < 1.34) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨⟨h4, ⟨hd02, hd12⟩, hd03, hd13, hd23⟩, heta⟩
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr]
  have hbox := MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  obtain ⟨-, -, -, -, -, -, -, hcolB, -, -, -, -⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hETAge : (1.34 : ℝ) ≤ eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) := by
    rw [← RADV_ETAY u0 u1 (f (i + 1)) hcolB, ← show ([u0, u1, f (i + 1)].toFinset : Set V3) = {u0,
      u1, f (i + 1)} by
      ext; simp]
    exact not_lt.mp heta
  rcases proj_bank_FHBVYXZv2a hnl (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i))
      hbox.1 hbox.2.1 hbox.2.2.1 hd02.le hbox.2.2.2.2.1 hd03.le hbox.2.2.2.2.2.2.1 hd23.le
      hbox.2.2.2.2.2.2.2.2.2.2.1 hd13.le hbox.2.2.2.2.2.2.2.2.1 hd12.le with hdisj | hdisj | hdisj
  · change 0.0057 ≤ gamma4fgcy _ _ _ _ _ _ lmfun; linarith
  · exact absurd hdisj (not_lt.mpr hbox.2.2.2.2.2.2.2.2.2.2.2.2.1.le)
  · exact absurd hdisj (not_lt.mpr ((sq_le_sq₀ (by norm_num) (ETA_Y_POS_LE_ALT _ _ _)).mpr hETAge))

theorem p25w4_deltaX_sym23 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x3 x2 x4 x6 x5 := by unfold deltaX; ring

theorem p25w4_dihY_sym23 (a b c d e g : ℝ) : dihY a b c d e g = dihY a c b d g e := by
  change dihXf _ _ _ _ _ _ = dihXf _ _ _ _ _ _
  unfold dihXf
  rw [p25w4_deltaX_sym23, show deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
    deltaX4 (a * a) (c * c) (b * b) (d * d) (g * g) (e * e) by unfold deltaX4; ring]

theorem p25w4_deltaX_sym26 (x1 x2 x3 x4 x5 x6 : ℝ) :
    deltaX x1 x2 x3 x4 x5 x6 = deltaX x1 x6 x5 x4 x3 x2 := by unfold deltaX; ring

theorem p25w4_dihY_sym26 (a b c d e g : ℝ) : dihY a b c d e g = dihY a g e d c b := by
  change dihXf _ _ _ _ _ _ = dihXf _ _ _ _ _ _
  unfold dihXf
  rw [p25w4_deltaX_sym26, show deltaX4 (a * a) (b * b) (c * c) (d * d) (e * e) (g * g) =
    deltaX4 (a * a) (g * g) (e * e) (d * d) (c * c) (b * b) by unfold deltaX4; ring]

theorem p25w4_rad2YP25_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    rad2YP25 y1 y2 y3 y4 y5 y6 = rad2YP25 y1 y3 y2 y4 y6 y5 := by
  unfold rad2YP25 rad2XP25 rad2X
  rw [show rhoX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) =
    rhoX (y1 * y1) (y3 * y3) (y2 * y2) (y4 * y4) (y6 * y6) (y5 * y5) by unfold rhoX; ring,
    p25w4_deltaX_sym23]

theorem p25w4_gamma4fgcy_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) (f : ℝ → ℝ) :
    gamma4fgcyP25 y1 y2 y3 y4 y5 y6 f = gamma4fgcyP25 y1 y3 y2 y4 y6 y5 f := by
  unfold gamma4fgcyP25 vol4fP25 volY volXf solY
  rw [p25w4_deltaX_sym23]; simp only [p25w4_dihY_sym23, p25w4_dihY_sym26]; ring

theorem real_model_fhbv2_sym (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, (cc_4 V u0 u1 f i ∧
          (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) ∧
        ¬ (hl [u0, u1, f i] < 1.34) →
      0.0057 ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨⟨h4, ⟨hd02, hd12⟩, hd03, hd13, hd23⟩, heta⟩
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    ⟨hd02, hd12⟩ hd03 hd13 hd23 hr]
  obtain ⟨-, -, -, -, -, -, hcolA, -, -, -, -, -⟩ := CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hETAge : (1.34 : ℝ) ≤ eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) := by
    rw [← RADV_ETAY u0 u1 (f i) hcolA, ← show ([u0, u1, f i].toFinset : Set V3) = {u0, u1, f i} by
      ext; simp]
    exact not_lt.mp heta
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rcases proj_bank_FHBVYXZv2a hnl (dist u0 u1) (dist u0 (f (i + 1))) (dist u0 (f i))
      (dist (f i) (f (i + 1))) (dist u1 (f i)) (dist u1 (f (i + 1)))
      hlo1 hhi1 hd03lo hd03.le hd02lo hd02.le hd23lo hd23.le hd12lo hd12.le hd13lo hd13.le with
      hdisj | hdisj | hdisj
  · change (0.0057 : ℝ) < gamma4fgcyP25 _ _ _ _ _ _ lmfun at hdisj
    rw [p25w4_gamma4fgcy_sym23] at hdisj; linarith
  · change rad2YP25 _ _ _ _ _ _ > 2 at hdisj
    rw [p25w4_rad2YP25_sym23] at hdisj; linarith
  · exact absurd hdisj (not_lt.mpr ((sq_le_sq₀ (by norm_num) (ETA_Y_POS_LE_ALT _ _ _)).mpr hETAge))

theorem CC_3_PROPS (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1))
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (hn : 1 < n)
    (hno4 : ¬ cc_4 V u0 u1 f i) :
    ccKe V [u0, u1, f i] = 3 ∧
      barV V 3 (ccUh V [u0, u1, f i]) ∧
      barV V 3 (ccUh V [u1, u0, f (i + 1)]) ∧
      betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) = 0 ∧
      betaBumpV1 V {u0, u1} (ccCell V [u1, u0, f (i + 1)]) = 0 ∧
      ccKe V [u1, u0, f (i + 1)] = 3 ∧
      ccCell V [u0, u1, f i] ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      ccCell V [u1, u0, f (i + 1)] ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      ccCell V [u0, u1, f i] ≠ ccCell V [u1, u0, f (i + 1)] ∧
      ¬ Collinear3 u0 u1 (f i) ∧ ¬ Collinear3 u0 u1 (f (i + 1)) ∧
      hl [u0, u1, f i] < Real.sqrt 2 ∧ hl [u0, u1, f (i + 1)] < Real.sqrt 2 ∧
      hl [u1, u0, f (i + 1)] < Real.sqrt 2 ∧
      leaf V [u0, u1, f i] ∧ leaf V [u0, u1, f (i + 1)] ∧
      leaf V [u1, u0, f (i + 1)] ∧
      2 ≤ dist u0 u1 ∧ 2 ≤ dist u0 (f i) ∧ 2 ≤ dist u0 (f (i + 1)) ∧
      2 ≤ dist u1 (f i) ∧ 2 ≤ dist u1 (f (i + 1)) ∧
      dist u0 u1 ≤ 2 * Real.sqrt 2 ∧ dist u0 (f i) ≤ 2 * Real.sqrt 2 ∧
      dist u0 (f (i + 1)) ≤ 2 * Real.sqrt 2 ∧
      dist u1 (f i) ≤ 2 * Real.sqrt 2 ∧
      dist u1 (f (i + 1)) ≤ 2 * Real.sqrt 2 ∧
      eta_y (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) < Real.sqrt 2 ∧
      eta_y (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1))) < Real.sqrt 2 ∧
      ¬ nullSet (ccCell V [u0, u1, f i]) ∧
      ¬ nullSet (ccCell V [u1, u0, f (i + 1)]) ∧
      azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1)) ∧
      (∃ y4, 2 ≤ y4 ∧ y4 ≤ 2 * Real.sqrt 2 ∧
        0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) ∧
        dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
            (dist u1 (f (i + 1))) (dist u1 (f i)) ≤ azim u0 u1 (f i) (f (i + 1)) ∧
        2 ≤ rad2YP25 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) y4
          (dist u1 (f (i + 1))) (dist u1 (f i)) ∧
        (azim u0 u1 (f i) (f (i + 1)) < Real.pi ∧
            dist (f i) (f (i + 1)) ≤ 2 * Real.sqrt 2 →
          y4 = dist (f i) (f (i + 1)))) := by
  simp only [cc_4] at hno4
  obtain ⟨hk3b, hk3a, hsubA, hsubB, hne⟩ :=
    NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i hp hs hr hnc rfl hn hno4
  simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at hk3b hk3a hsubA hsubB hne
  have hleafA := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hleafB := LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr
  have hleafB2 := (ZASUVOR hp hs hleafB).1
  have hbarA := (Classical.choose_spec (cc_uh_exists V [u0, u1, f i]) hp hs hleafA).1
  have hbarB := (Classical.choose_spec (cc_uh_exists V [u1, u0, f (i + 1)]) hp hs hleafB2).1
  have hnnA := CC_CELL_NOT_NULLSET (V := V) (ul := [u0, u1, f i]) hp hs hleafA
  have hnnB := CC_CELL_NOT_NULLSET (V := V) (ul := [u1, u0, f (i + 1)]) hp hs hleafB2
  have hbb : ∀ {wl : List V3}, ccKe V wl = 3 → barV V 3 (ccUh V wl) → ¬ nullSet (ccCell V wl) →
      betaBumpV1 V {u0, u1} (ccCell V wl) = 0 := fun {wl} hk3 hbar hnn => by
    have h3 : ccCell V wl = mcell 3 V (ccUh V wl) := by
      change mcell (ccKe V wl) V (ccUh V wl) = _
      rw [hk3]
    rw [h3]; exact BumpP4.MCELL_BUMP_0 V (ccUh V wl) {u0, u1} 3 (by omega) hp hs hbar (h3 ▸ hnn)
  obtain ⟨-, hd12i, hd02i, hd01i, hi12, hi02, hi01, hetai⟩ := LEAF_DOMAIN V [u0, u1, f i] hs hp
    hleafA
  obtain ⟨-, hd12s, hd02s, -, hi12s, hi02s, -, hetas⟩ := LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp
    hleafB
  obtain ⟨y4, hy4a, hy4b, hy4c, hy4d, hy4e, hy4f⟩ :=
    WEDGE3_Y4 V f w0 n i u0 u1 (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
      (dist u1 (f (i + 1))) (dist u1 (f i)) hnl hn hp hs hnc hr hcey hno4 rfl rfl rfl rfl rfl
  exact ⟨hk3a, hbarA, hbarB, hbb hk3a hbarA hnnA, hbb hk3b hbarB hnnB, hk3b, hsubA, hsubB, hne,
    by simpa using GBEWYFX hp hs hleafA, by simpa using GBEWYFX hp hs hleafB,
    hleafA.2, hleafB.2, hleafB2.2, hleafA, hleafB, hleafB2,
    hd01i, hd02i, hd02s, hd12i, hd12s, hi01.le, hi02.le, hi02s.le, hi12.le, hi12s.le,
    hetai, hetas, hnnA, hnnB,
    LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr,
    ⟨y4, hy4a, hy4b, hy4c, hy4d, hy4e, fun h => hy4f h.1 h.2⟩⟩

theorem real_model_gckb (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, 0.606 ≤ azim_mcell V f u0 u1 i := by
  intro i
  have hbank := proj_bank_GCKBQEA hnl
  have hle8 : ∀ q : ℝ, q ≤ 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := fun _ hq => mi_sqrt8_eq.symm ▸ hq
  by_cases h4 : cc_4 V u0 u1 f i
  · obtain ⟨hlo1, hhi1, hd02lo, hd02hi, hd03lo, hd03hi, hd23lo, hd23hi, hd12lo, hd12hi,
      hd13lo, hd13hi, -, -⟩ :=
      MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
    rw [c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
    linarith [hbank _ _ _ _ _ _ hlo1 hhi1 hd02lo (hle8 _ hd02hi.le) hd03lo (hle8 _ hd03hi.le)
      hd23lo (hle8 _ hd23hi.le) hd13lo (hle8 _ hd13hi.le) hd12lo (hle8 _ hd12hi.le)]
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hd02lo, hd03lo, hd12lo, hd13lo, -, hd02hi, hd03hi, hd12hi, hd13hi,
      -, -, -, -, haz, y4, hy4lo, hy4hi, -, hdih, -, -⟩ :=
      CC_3_PROPS V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn h4
    rw [haz]
    linarith [hbank _ _ _ _ _ _ hcey.1 hcey.2 hd02lo (hle8 _ hd02hi) hd03lo (hle8 _ hd03hi)
      hy4lo (hle8 _ hy4hi) hd13lo (hle8 _ hd13hi) hd12lo (hle8 _ hd12hi)]

private theorem p25w6_order_azim_sum2pi0 (x y z : V3) (n : ℕ) (g : ℕ → V3)
    (h1 : ¬ Collinear3 x y z) (h2 : ∀ i, i < n → ¬ Collinear3 x y (g i))
    (h3 : g n = g 0) (hn : 1 < n)
    (h4 : ∀ j k, j < n → k < n → j < k → azim x y z (g j) < azim x y z (g k)) :
    ∑ i ∈ Finset.Icc 0 (n - 1), azim x y (g i) (g (i + 1)) = 2 * Real.pi := by
  have key : ∀ p q, p < q → q < n → azim x y (g p) (g q) = azim x y z (g q) - azim x y z (g p) :=
    fun p q hpq hqn => by
      have h := AZIM_BASE_SHIFT_LE x y z (g p) (g p) (g q) h1 (h2 p (by omega)) (h2 p (by omega))
        (h2 q hqn) le_rfl (h4 p q (by omega) hqn hpq).le
      rw [azim_self] at h; linarith
  have hIcc : Finset.Icc 0 (n - 1) = Finset.range n := by ext; simp; omega
  have tel : ∀ m, m ≤ n - 1 → ∑ i ∈ Finset.range m, azim x y (g i) (g (i + 1)) =
      azim x y z (g m) - azim x y z (g 0) := by
    intro m hm; induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), key k (k + 1) (by omega) (by omega)]; ring
  rw [hIcc, show n = n - 1 + 1 by omega, Finset.sum_range_succ, tel (n - 1) le_rfl,
    show n - 1 + 1 = n by omega, h3]
  have hpos : 0 < azim x y (g 0) (g (n - 1)) := by
    rw [key 0 (n - 1) (by omega) (by omega)]; linarith [h4 0 (n - 1) (by omega) (by omega) (by
      omega)]
  have hc := azim_compl (h2 0 (by omega)) (h2 (n - 1) (by omega))
  simp only [hpos.ne', ↓reduceIte] at hc
  rw [key 0 (n - 1) (by omega) (by omega)] at hc; linarith

theorem real_model_sum_azim (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∑ i ∈ Finset.Icc 0 (n - 1), azim_mcell V f u0 u1 i = 2 * Real.pi := by
  have hcol : ∀ i, i < n → ¬ Collinear3 u0 u1 (f i) :=
    fun i _ => LEAF_RANK_COLLINEAR V [u0, u1] w0 n f i hp hs hr
  rw [← p25w6_order_azim_sum2pi0 u0 u1 w0 n f hnc hcol (by simpa using hr.2.1 0) hn hr.2.2]
  exact Finset.sum_congr rfl fun i _ => LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr

theorem pkLeafRankCriticalEdge (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hcc : ¬ cellClusterInequality V) (hnl : pack_nonlinear_non_ox3q1h) :
    ∃ u0 u1 n w0 f : _, 1 < n ∧ HasSizeP25 (s_leaf V [u0, u1]) n ∧ u0 ≠ u1 ∧
      hminus ≤ hl [u0, u1] ∧ hl [u0, u1] ≤ hplus ∧
      ¬ Collinear3 u0 u1 w0 ∧ leaf_rank V [u0, u1] w0 n f ∧
      u0 ∈ V ∧ u1 ∈ V ∧ periodic f n ∧
      (∀ j, leaf V [u0, u1, f j]) ∧ criticalEdgeY (dist u0 u1) ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 := by
  have hnot : ¬ ∀ u0 u1 : V3, u0 ≠ u1 → hminus ≤ hl [u0, u1] → hl [u0, u1] ≤ hplus →
      0 ≤ setSum {X | {u0, u1} ∈ edgeX V X ∧ X ∈ mcellSet V} fun X =>
        gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X :=
    fun h => hcc (CELL_CLUSTER_ESTIMATE_REDUCE V hp hs h)
  push Not at hnot
  obtain ⟨u0, u1, hu0ne, hlo, hhi, hneg⟩ := hnot
  set n : ℕ := (s_leaf V [u0, u1]).ncard
  have hsize : HasSizeP25 (s_leaf V [u0, u1]) n := ⟨S_LEAF_FINITE V [u0, u1] hp hs, rfl⟩
  have hn1 : 1 < n := by
    by_contra hle; push Not at hle
    exact not_le.mpr hneg (CELL_CLUSTER_N_LE_1 V u0 u1 hnl hp hs hlo hhi hle)
  have hw0 : ∃ w0 : V3, ¬ Collinear3 u0 u1 w0 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, (u1 - u0 : V3).ofLp i ≠ 0 := by
      by_contra h; push Not at h; exact sub_ne_zero.mpr hu0ne.symm (by ext j; exact h j)
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := by fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by
      decide⟩; exact ⟨0, by decide⟩]
    refine ⟨u0 + WithLp.toLp 2 (Pi.single j (1 : ℝ)), fun hc => ?_⟩
    obtain ⟨c, hc⟩ := (collinear3_iff_smul hu0ne.symm).mp hc
    rw [add_sub_cancel_left] at hc
    have h0 : (0 : ℝ) = c * (u1 - u0 : V3).ofLp i := by
      simpa [Pi.single_eq_of_ne hj.symm] using congrFun (congrArg WithLp.ofLp hc) i
    have hc0 : c = 0 := (mul_eq_zero.mp h0.symm).resolve_right hi
    have h1 : (1 : ℝ) = 0 := by
      simpa [hc0, Pi.single_eq_same] using congrFun (congrArg WithLp.ofLp hc) j
    exact one_ne_zero h1
  obtain ⟨w0, hnc⟩ := hw0
  obtain ⟨f, hfimg, hfper, hfmono⟩ := LEAF_RANKING_LEMMA V [u0, u1] w0 n (by omega) hp hs hsize hnc
  have hr : leaf_rank V [u0, u1] w0 n f := ⟨hfimg, hfper, hfmono⟩
  have hleaf : ∀ j, leaf V [u0, u1, f j] := fun j => (LEAF_RANK_S_LEAF V [u0, u1] w0 n f j hr).1
  have hsub := BARV_SUBSET V 2 [u0, u1, f 0] (hleaf 0).1
  have hmem0 : u0 ∈ V := hsub (by simp)
  have hmem1 : u1 ∈ V := hsub (by simp)
  have hneg2 : ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 := by
    have hgg : ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i =
        setSum {X : Set V3 | X ∈ mcellSet V ∧ ({u0, u1} : Set V3) ∈ edgeX V X}
          (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) :=
      LEAF_RANK_GG_SUM V [u0, u1] w0 n f hn1 hp hs hsize hmem0 hmem1 hnc hr
    rw [hgg]; convert hneg using 1
    exact p25w3_setSum_congr (by ext X; exact and_comm)
  exact ⟨u0, u1, n, w0, f, hn1, hsize, hu0ne, hlo, hhi, hnc, hr, hmem0, hmem1,
    LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr, hleaf,
    ⟨by linarith [HL_2 u0 u1], by linarith [HL_2 u0 u1]⟩, hneg2⟩

theorem pkLeafRankAzimPointwise (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1)) :=
  fun i => LEAF_RANK_REUHADY V [u0, u1] w0 n f i hn hp hs hsize hnc hr

theorem LEAF_RANK_PROPS (V : Set V3) (hp : Packing V) (hs : saturated V)
    (hcc : ¬ cellClusterInequality V) (hnl : pack_nonlinear_non_ox3q1h) :
    ∃ u0 u1 n w0 f : _, 1 < n ∧ HasSizeP25 (s_leaf V [u0, u1]) n ∧ u0 ≠ u1 ∧
      hminus ≤ hl [u0, u1] ∧ hl [u0, u1] ≤ hplus ∧
      ¬ Collinear3 u0 u1 w0 ∧ leaf_rank V [u0, u1] w0 n f ∧
      u0 ∈ V ∧ u1 ∈ V ∧ periodic f n ∧
      (∀ j, leaf V [u0, u1, f j]) ∧ criticalEdgeY (dist u0 u1) ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i < 0 ∧
      ∑ i ∈ Finset.Icc 0 (n - 1), azim_mcell V f u0 u1 i = 2 * Real.pi ∧
      (∀ i, azim_mcell V f u0 u1 i = azim u0 u1 (f i) (f (i + 1))) ∧
      cc_bool_model_v11 (cc_data_v8 V f u0 u1) ∧
      cc_bool_prep_v11 (cc_data_v8 V f u0 u1) := by
  obtain ⟨u0, u1, n, w0, f, hn, hsize, hu0ne, hlo, hhi, hnc, hr, h0, h1, hper,
    hleaf, hcey, hneg⟩ := pkLeafRankCriticalEdge V hp hs hcc hnl
  exact ⟨u0, u1, n, w0, f, hn, hsize, hu0ne, hlo, hhi, hnc, hr, h0, h1, hper,
    hleaf, hcey, hneg,
    real_model_sum_azim V u0 u1 w0 n f hnl hn hp hs hsize h0 h1 hper hnc hcey hr,
    pkLeafRankAzimPointwise V u0 u1 w0 n f hn hp hs hsize h0 h1 hper hnc hcey hr,
    cc_bool_model_data V f w0 n u0 u1 hnl hn hp hs hsize h0 h1 hnc hcey hr,
    cc_prep_model_data V f w0 n u0 u1 hn hp hs hnc hr⟩

theorem ox3q1h_merge_combine {τ c1 c2 c3 c4 b1 b2 b3 b4 d1 d2 d3 d4 y12 y23 y34 y41 : ℝ}
    {Y bbA bbB γβ γ2 γ3 γ4 dih1 dih2 dih3 dih4 a12 a14 a23 a34 b12 b14 b23 b34 : ℝ}
    (hsum : dih1 + dih2 + dih3 + dih4 = 2 * Real.pi)
    (hbeta : γβ / 2 + (bbA - bbB) + τ * dih1 + b1 * Y + c1 * (a12 + a14 + b14 + b12) + d1 > 0)
    (hq2 : γ2 + τ * dih2 + b2 * Y + c2 * (a23 + a12 + b12 + b23) + d2 > 0)
    (hq3 : γ3 + τ * dih3 + b3 * Y + c3 * (a34 + a23 + b23 + b34) + d3 > 0)
    (hq4 : γ4 + τ * dih4 + b4 * Y + c4 * (a14 + a34 + b34 + b14) + d4 > 0)
    (hconst : 2 * Real.pi * τ + (b1 + b2 + b3 + b4) * Y + 2 * (c1 + c2) * y12
        + 2 * (c2 + c3) * y23 + 2 * (c3 + c4) * y34 + 2 * (c4 + c1) * y41
        + (d1 + d2 + d3 + d4) < 0)
    (hy12 : y12 = (a12 + b12) / 2) (hy23 : y23 = (a23 + b23) / 2)
    (hy34 : y34 = (a34 + b34) / 2) (hy41 : y41 = (a14 + b14) / 2) :
    0 < γβ / 2 + (bbA - bbB) + γ2 + γ3 + γ4 := by
  have h1 : τ * dih1 + τ * dih2 + τ * dih3 + τ * dih4 = 2 * Real.pi * τ := by
    linear_combination τ * hsum
  have h2 : c1 * (a12 + a14 + b14 + b12) + c2 * (a23 + a12 + b12 + b23)
      + c3 * (a34 + a23 + b23 + b34) + c4 * (a14 + a34 + b34 + b14) =
      2 * (c1 + c2) * y12 + 2 * (c2 + c3) * y23 + 2 * (c3 + c4) * y34 + 2 * (c4 + c1) * y41 := by
    rw [hy12, hy23, hy34, hy41]; ring
  linarith

end Kepler.Text
end

/-! ### Section: `OxMerge` -/
section
/-!
# 3q1h Inequality Merge and Quarter/3-Cell Bounds (`Kepler.Text.Packing.Ox3q1h.OxMerge`)

Unpacks the `ox3q1hP25` nonlinear inequality bundle onto the real cell-cluster
model (`real_model_ox3q1h_merge`), bridges 3-cell `gammaX`/`dihX` witnesses to
`gamma3f`/`dihY`, proves critical-weight bounds (`critical_weight1a`,
`critical_weight1b`), and derives the `real_model_quqy`/`azim1`/`gaz4`/`gaz6` clauses.
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

private theorem ox3q1h_box_bound (hox : ox3q1hP25)
    {Y C1 K2 K3 K4 a12 a14 a23 a34 b12 b14 b23 b34 : ℝ}
    (hYl : 2 * hminus ≤ Y) (hYh : Y ≤ 2 * hplus)
    (hC1l : 2 * hminus ≤ C1) (hC1h : C1 ≤ 2 * hplus)
    (hK2l : 2 ≤ K2) (hK2u : K2 ≤ 2 * hminus)
    (hK3l : 2 ≤ K3) (hK3u : K3 ≤ 2 * hminus)
    (hK4l : 2 ≤ K4) (hK4u : K4 ≤ 2 * hminus)
    (ha12l : 2 ≤ a12) (ha12h : a12 < 2 * hminus)
    (hb12l : 2 ≤ b12) (hb12h : b12 < 2 * hminus)
    (ha14l : 2 ≤ a14) (ha14h : a14 < 2 * hminus)
    (hb14l : 2 ≤ b14) (hb14h : b14 < 2 * hminus)
    (ha23l : 2 ≤ a23) (ha23h : a23 < 2 * hminus)
    (hb23l : 2 ≤ b23) (hb23h : b23 < 2 * hminus)
    (ha34l : 2 ≤ a34) (ha34h : a34 < 2 * hminus)
    (hb34l : 2 ≤ b34) (hb34h : b34 < 2 * hminus)
    (hdih : dihY Y a12 a14 C1 b14 b12 + dihY Y a23 a12 K2 b12 b23 +
      dihY Y a34 a23 K3 b23 b34 + dihY Y a14 a34 K4 b34 b14 = 2 * Real.pi) :
    0 ≤ gamma4fgcy Y a12 a14 C1 b14 b12 lmfun / 2 + bump (Y / 2) - bump (C1 / 2) +
      gamma4fgcy Y a14 a34 K4 b34 b14 lmfun + gamma4fgcy Y a34 a23 K3 b23 b34 lmfun +
      gamma4fgcy Y a23 a12 K2 b12 b23 lmfun := by
  obtain ⟨g0_0, g0_1, g0_2, g0_3, g0_4, hox⟩ := hox
  obtain ⟨g1_0, g1_1, g1_2, g1_3, g1_4, hox⟩ := hox
  obtain ⟨g2_0, g2_1, g2_2, g2_3, g2_4, hox⟩ := hox
  obtain ⟨g3_0, g3_1, g3_2, g3_3, g3_4, hox⟩ := hox
  obtain ⟨g4_0, g4_1, g4_2, g4_3, g4_4, hox⟩ := hox
  obtain ⟨g5_0, g5_1, g5_2, g5_3, g5_4, hox⟩ := hox
  obtain ⟨g6_0, g6_1, g6_2, g6_3, g6_4, hox⟩ := hox
  obtain ⟨g7_0, g7_1, g7_2, g7_3, g7_4, hox⟩ := hox
  obtain ⟨g8_0, g8_1, g8_2, g8_3, g8_4, hox⟩ := hox
  obtain ⟨g9_0, g9_1, g9_2, g9_3, g9_4, hox⟩ := hox
  obtain ⟨g10_0, g10_1, g10_2, g10_3, g10_4, hox⟩ := hox
  obtain ⟨g11_0, g11_1, g11_2, g11_3, g11_4, hox⟩ := hox
  obtain ⟨g12_0, g12_1, g12_2, g12_3, g12_4, hox⟩ := hox
  obtain ⟨g13_0, g13_1, g13_2, g13_3, g13_4, hox⟩ := hox
  obtain ⟨g14_0, g14_1, g14_2, g14_3, g14_4, hox⟩ := hox
  obtain ⟨g15_0, g15_1, g15_2, g15_3, g15_4, hox⟩ := hox
  obtain ⟨g16_0, g16_1, g16_2, g16_3, g16_4, hox⟩ := hox
  obtain ⟨g17_0, g17_1, g17_2, g17_3, g17_4, hox⟩ := hox
  obtain ⟨g18_0, g18_1, g18_2, g18_3, g18_4, hox⟩ := hox
  obtain ⟨g19_0, g19_1, g19_2, g19_3, g19_4, hox⟩ := hox
  obtain ⟨g20_0, g20_1, g20_2, g20_3, g20_4, hox⟩ := hox
  obtain ⟨g21_0, g21_1, g21_2, g21_3, g21_4, hox⟩ := hox
  obtain ⟨g22_0, g22_1, g22_2, g22_3, g22_4, hox⟩ := hox
  obtain ⟨g23_0, g23_1, g23_2, g23_3, g23_4, hox⟩ := hox
  obtain ⟨g24_0, g24_1, g24_2, g24_3, g24_4, hox⟩ := hox
  obtain ⟨g25_0, g25_1, g25_2, g25_3, g25_4, hox⟩ := hox
  obtain ⟨g26_0, g26_1, g26_2, g26_3, g26_4, hox⟩ := hox
  obtain ⟨g27_0, g27_1, g27_2, g27_3, g27_4, hox⟩ := hox
  obtain ⟨g28_0, g28_1, g28_2, g28_3, g28_4, hox⟩ := hox
  obtain ⟨g29_0, g29_1, g29_2, g29_3, g29_4, hox⟩ := hox
  obtain ⟨g30_0, g30_1, g30_2, g30_3, g30_4, hox⟩ := hox
  obtain ⟨g31_0, g31_1, g31_2, g31_3, g31_4, hox⟩ := hox
  obtain ⟨g32_0, g32_1, g32_2, g32_3, g32_4, hox⟩ := hox
  obtain ⟨g33_0, g33_1, g33_2, g33_3, g33_4, hox⟩ := hox
  obtain ⟨g34_0, g34_1, g34_2, g34_3, g34_4, hox⟩ := hox
  obtain ⟨g35_0, g35_1, g35_2, g35_3, g35_4, hox⟩ := hox
  obtain ⟨g36_0, g36_1, g36_2, g36_3, g36_4, hox⟩ := hox
  obtain ⟨g37_0, g37_1, g37_2, g37_3, g37_4, hox⟩ := hox
  obtain ⟨g38_0, g38_1, g38_2, g38_3, g38_4, hox⟩ := hox
  obtain ⟨g39_0, g39_1, g39_2, g39_3, g39_4, hox⟩ := hox
  obtain ⟨g40_0, g40_1, g40_2, g40_3, g40_4, hox⟩ := hox
  obtain ⟨g41_0, g41_1, g41_2, g41_3, g41_4, hox⟩ := hox
  obtain ⟨g42_0, g42_1, g42_2, g42_3, g42_4, hox⟩ := hox
  obtain ⟨g43_0, g43_1, g43_2, g43_3, g43_4, hox⟩ := hox
  obtain ⟨g44_0, g44_1, g44_2, g44_3, g44_4, hox⟩ := hox
  obtain ⟨g45_0, g45_1, g45_2, g45_3, g45_4⟩ := hox
  let leaf {τ c1 c2 c3 c4 b1 b2 b3 b4 d1 d2 d3 d4 yl yh cl ch k2l k2h k3l k3h k4l k4h : ℝ}
      (g0 : ∀ y1 y12 y23 y34 y41 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y12 → y12 ≤ 2 * hminus →
        2 ≤ y23 → y23 ≤ 2 * hminus → 2 ≤ y34 → y34 ≤ 2 * hminus → 2 ≤ y41 → y41 ≤ 2 * hminus →
        2 * Real.pi * τ + (b1 + b2 + b3 + b4) * y1 + 2 * (c1 + c2) * y12 + 2 * (c2 + c3) * y23 +
        2 * (c3 + c4) * y34 + 2 * (c4 + c1) * y41 + (d1 + d2 + d3 + d4) < 0)
      (g1 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y2 → y2 ≤ 2 * hminus →
        2 ≤ y3 → y3 ≤ 2 * hminus → cl ≤ y4 → y4 ≤ ch → 2 ≤ y5 → y5 ≤ 2 * hminus →
        2 ≤ y6 → y6 ≤ 2 * hminus → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun / 2 +
        (bump (y1 / 2) - bump (y4 / 2)) + τ * dihY y1 y2 y3 y4 y5 y6 + b1 * y1 +
        c1 * (y2 + y3 + y5 + y6) + d1 > 0)
      (g2 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y2 → y2 ≤ 2 * hminus →
        2 ≤ y3 → y3 ≤ 2 * hminus → k2l ≤ y4 → y4 ≤ k2h → 2 ≤ y5 → y5 ≤ 2 * hminus →
        2 ≤ y6 → y6 ≤ 2 * hminus → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
        τ * dihY y1 y2 y3 y4 y5 y6 + b2 * y1 + c2 * (y2 + y3 + y5 + y6) + d2 > 0)
      (g3 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y2 → y2 ≤ 2 * hminus →
        2 ≤ y3 → y3 ≤ 2 * hminus → k3l ≤ y4 → y4 ≤ k3h → 2 ≤ y5 → y5 ≤ 2 * hminus →
        2 ≤ y6 → y6 ≤ 2 * hminus → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
        τ * dihY y1 y2 y3 y4 y5 y6 + b3 * y1 + c3 * (y2 + y3 + y5 + y6) + d3 > 0)
      (g4 : ∀ y1 y2 y3 y4 y5 y6 : ℝ, yl ≤ y1 → y1 ≤ yh → 2 ≤ y2 → y2 ≤ 2 * hminus →
        2 ≤ y3 → y3 ≤ 2 * hminus → k4l ≤ y4 → y4 ≤ k4h → 2 ≤ y5 → y5 ≤ 2 * hminus →
        2 ≤ y6 → y6 ≤ 2 * hminus → gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun +
        τ * dihY y1 y2 y3 y4 y5 y6 + b4 * y1 + c4 * (y2 + y3 + y5 + y6) + d4 > 0)
      (hyl : yl ≤ Y) (hyh : Y ≤ yh) (hcl : cl ≤ C1) (hch : C1 ≤ ch)
      (hk2l : k2l ≤ K2) (hk2h : K2 ≤ k2h) (hk3l : k3l ≤ K3) (hk3h : K3 ≤ k3h)
      (hk4l : k4l ≤ K4) (hk4h : K4 ≤ k4h) :
      0 ≤ gamma4fgcy Y a12 a14 C1 b14 b12 lmfun / 2 + bump (Y / 2) - bump (C1 / 2) +
        gamma4fgcy Y a14 a34 K4 b34 b14 lmfun + gamma4fgcy Y a34 a23 K3 b23 b34 lmfun +
        gamma4fgcy Y a23 a12 K2 b12 b23 lmfun := by
    have key := ox3q1h_merge_combine hdih
      (g1 Y a12 a14 C1 b14 b12 hyl hyh ha12l ha12h.le ha14l ha14h.le hcl hch
        hb14l hb14h.le hb12l hb12h.le)
      (g2 Y a23 a12 K2 b12 b23 hyl hyh ha23l ha23h.le ha12l ha12h.le hk2l hk2h
        hb12l hb12h.le hb23l hb23h.le)
      (g3 Y a34 a23 K3 b23 b34 hyl hyh ha34l ha34h.le ha23l ha23h.le hk3l hk3h
        hb23l hb23h.le hb34l hb34h.le)
      (g4 Y a14 a34 K4 b34 b14 hyl hyh ha14l ha14h.le ha34l ha34h.le hk4l hk4h
        hb34l hb34h.le hb14l hb14h.le)
      (g0 Y ((a12 + b12) / 2) ((a23 + b23) / 2) ((a34 + b34) / 2) ((a14 + b14) / 2) hyl hyh
        (by linarith only [ha12l, hb12l]) (by linarith only [ha12h, hb12h])
        (by linarith only [ha23l, hb23l]) (by linarith only [ha23h, hb23h])
        (by linarith only [ha34l, hb34l]) (by linarith only [ha34h, hb34h])
        (by linarith only [ha14l, hb14l]) (by linarith only [ha14h,
          hb14h]))
      rfl rfl rfl rfl
    linarith only [key]
  rcases le_total (2 * Kepler.Text.h0) Y with hY0 | hY0
  · rcases le_total (2 * Kepler.Text.h0) C1 with hC0 | hC0
    · rcases le_total (hminus + 1) K4 with hK4a | hK4a
      · exact leaf g8_0 g8_1 g8_2 g8_3 g8_4 hY0 hYh hC0 hC1h hK2l hK2u hK3l hK3u hK4a hK4u
      rcases le_total (hminus + 1) K3 with hK3a | hK3a
      · exact leaf g9_0 g9_1 g9_2 g9_3 g9_4 hY0 hYh hC0 hC1h hK2l hK2u hK3a hK3u hK4l hK4a
      rcases le_total (hminus + 1) K2 with hK2a | hK2a
      · exact leaf g10_0 g10_1 g10_2 g10_3 g10_4 hY0 hYh hC0 hC1h hK2a hK2u hK3l hK3a hK4l hK4a
      rcases le_total (Kepler.Text.h0 + hplus) Y with hYa | hYa
      · rcases le_total (1 * hminus / 2 + 3 / 2) K4 with hK4b | hK4b
        · exact leaf g11_0 g11_1 g11_2 g11_3 g11_4 hYa hYh hC0 hC1h hK2l hK2a hK3l hK3a hK4b hK4a
        rcases le_total (1 * hminus / 2 + 3 / 2) K3 with hK3b | hK3b
        · exact leaf g12_0 g12_1 g12_2 g12_3 g12_4 hYa hYh hC0 hC1h hK2l hK2a hK3b hK3a hK4l hK4b
        rcases le_total (1 * hminus / 2 + 3 / 2) K2 with hK2b | hK2b
        · exact leaf g13_0 g13_1 g13_2 g13_3 g13_4 hYa hYh hC0 hC1h hK2b hK2a hK3l hK3b hK4l hK4b
        rcases le_total (Kepler.Text.h0 + hplus) C1 with hC1a | hC1a
        · exact leaf g14_0 g14_1 g14_2 g14_3 g14_4 hYa hYh hC1a hC1h hK2l hK2b hK3l hK3b hK4l hK4b
        rcases le_total (1 * Kepler.Text.h0 / 2 + 3 * hplus / 2) Y with hYb | hYb
        · exact leaf g15_0 g15_1 g15_2 g15_3 g15_4 hYb hYh hC0 hC1a hK2l hK2b hK3l hK3b hK4l hK4b
        rcases le_total (1 * hminus / 4 + 7 / 4) K4 with hK4c | hK4c
        · exact leaf g16_0 g16_1 g16_2 g16_3 g16_4 hYa hYb hC0 hC1a hK2l hK2b hK3l hK3b hK4c hK4b
        rcases le_total (1 * hminus / 4 + 7 / 4) K3 with hK3c | hK3c
        · exact leaf g17_0 g17_1 g17_2 g17_3 g17_4 hYa hYb hC0 hC1a hK2l hK2b hK3c hK3b hK4l hK4c
        rcases le_total (1 * hminus / 4 + 7 / 4) K2 with hK2c | hK2c
        · exact leaf g18_0 g18_1 g18_2 g18_3 g18_4 hYa hYb hC0 hC1a hK2c hK2b hK3l hK3c hK4l hK4c
        rcases le_total (3 * Kepler.Text.h0 / 4 + 5 * hplus / 4) Y with hYc | hYc
        · exact leaf g19_0 g19_1 g19_2 g19_3 g19_4 hYc hYb hC0 hC1a hK2l hK2c hK3l hK3c hK4l hK4c
        rcases le_total (3 * Kepler.Text.h0 / 2 + 1 * hplus / 2) C1 with hC1b | hC1b
        · exact leaf g20_0 g20_1 g20_2 g20_3 g20_4 hYa hYc hC1b hC1a hK2l hK2c hK3l hK3c hK4l hK4c
        · exact leaf g21_0 g21_1 g21_2 g21_3 g21_4 hYa hYc hC0 hC1b hK2l hK2c hK3l hK3c hK4l hK4c
      · rcases le_total (1 * hminus / 2 + 3 / 2) K4 with hK4b | hK4b
        · exact leaf g22_0 g22_1 g22_2 g22_3 g22_4 hY0 hYa hC0 hC1h hK2l hK2a hK3l hK3a hK4b hK4a
        rcases le_total (1 * hminus / 2 + 3 / 2) K3 with hK3b | hK3b
        · exact leaf g23_0 g23_1 g23_2 g23_3 g23_4 hY0 hYa hC0 hC1h hK2l hK2a hK3b hK3a hK4l hK4b
        rcases le_total (1 * hminus / 2 + 3 / 2) K2 with hK2b | hK2b
        · exact leaf g24_0 g24_1 g24_2 g24_3 g24_4 hY0 hYa hC0 hC1h hK2b hK2a hK3l hK3b hK4l hK4b
        rcases le_total (Kepler.Text.h0 + hplus) C1 with hC1a | hC1a
        · rcases le_total (3 * Kepler.Text.h0 / 2 + 1 * hplus / 2) Y with hYa2 | hYa2
          · exact
              leaf g25_0 g25_1 g25_2 g25_3 g25_4 hYa2 hYa hC1a hC1h hK2l hK2b hK3l hK3b hK4l hK4b
          rcases le_total (1 * hminus / 4 + 7 / 4) K4 with hK4c | hK4c
          · exact
              leaf g26_0 g26_1 g26_2 g26_3 g26_4 hY0 hYa2 hC1a hC1h hK2l hK2b hK3l hK3b hK4c hK4b
          rcases le_total (1 * hminus / 4 + 7 / 4) K3 with hK3c | hK3c
          · exact
              leaf g27_0 g27_1 g27_2 g27_3 g27_4 hY0 hYa2 hC1a hC1h hK2l hK2b hK3c hK3b hK4l hK4c
          rcases le_total (1 * hminus / 4 + 7 / 4) K2 with hK2c | hK2c
          · exact
              leaf g28_0 g28_1 g28_2 g28_3 g28_4 hY0 hYa2 hC1a hC1h hK2c hK2b hK3l hK3c hK4l hK4c
          rcases le_total (1 * Kepler.Text.h0 / 2 + 3 * hplus / 2) C1 with hC1c | hC1c
          · rcases le_total (7 * Kepler.Text.h0 / 4 + 1 * hplus / 4) Y with hYd | hYd
            · exact
                leaf g29_0 g29_1 g29_2 g29_3 g29_4 hYd hYa2 hC1c hC1h hK2l hK2c hK3l hK3c hK4l hK4c
            · exact
                leaf g30_0 g30_1 g30_2 g30_3 g30_4 hY0 hYd hC1c hC1h hK2l hK2c hK3l hK3c hK4l hK4c
          · exact
              leaf g31_0 g31_1 g31_2 g31_3 g31_4 hY0 hYa2 hC1a hC1c hK2l hK2c hK3l hK3c hK4l hK4c
        · exact leaf g32_0 g32_1 g32_2 g32_3 g32_4 hY0 hYa hC0 hC1a hK2l hK2b hK3l hK3b hK4l hK4b
    · rcases le_total (hminus + 1) K4 with hK4a | hK4a
      · exact leaf g33_0 g33_1 g33_2 g33_3 g33_4 hY0 hYh hC1l hC0 hK2l hK2u hK3l hK3u hK4a hK4u
      rcases le_total (hminus + 1) K3 with hK3a | hK3a
      · exact leaf g34_0 g34_1 g34_2 g34_3 g34_4 hY0 hYh hC1l hC0 hK2l hK2u hK3a hK3u hK4l hK4a
      rcases le_total (hminus + 1) K2 with hK2a | hK2a
      · exact leaf g35_0 g35_1 g35_2 g35_3 g35_4 hY0 hYh hC1l hC0 hK2a hK2u hK3l hK3a hK4l hK4a
      rcases le_total (Kepler.Text.h0 + hplus) Y with hYa | hYa
      · rcases le_total (1 * hminus / 2 + 3 / 2) K4 with hK4b | hK4b
        · exact leaf g36_0 g36_1 g36_2 g36_3 g36_4 hYa hYh hC1l hC0 hK2l hK2a hK3l hK3a hK4b hK4a
        rcases le_total (1 * hminus / 2 + 3 / 2) K3 with hK3b | hK3b
        · exact leaf g37_0 g37_1 g37_2 g37_3 g37_4 hYa hYh hC1l hC0 hK2l hK2a hK3b hK3a hK4l hK4b
        rcases le_total (1 * hminus / 2 + 3 / 2) K2 with hK2b | hK2b
        · exact leaf g38_0 g38_1 g38_2 g38_3 g38_4 hYa hYh hC1l hC0 hK2b hK2a hK3l hK3b hK4l hK4b
        rcases le_total (1 * Kepler.Text.h0 / 2 + 3 * hplus / 2) Y with hYb | hYb
        · exact leaf g39_0 g39_1 g39_2 g39_3 g39_4 hYb hYh hC1l hC0 hK2l hK2b hK3l hK3b hK4l hK4b
        rcases le_total (1 * hminus / 4 + 7 / 4) K4 with hK4c | hK4c
        · exact leaf g40_0 g40_1 g40_2 g40_3 g40_4 hYa hYb hC1l hC0 hK2l hK2b hK3l hK3b hK4c hK4b
        rcases le_total (1 * hminus / 4 + 7 / 4) K3 with hK3c | hK3c
        · exact leaf g41_0 g41_1 g41_2 g41_3 g41_4 hYa hYb hC1l hC0 hK2l hK2b hK3c hK3b hK4l hK4c
        rcases le_total (1 * hminus / 4 + 7 / 4) K2 with hK2c | hK2c
        · exact leaf g42_0 g42_1 g42_2 g42_3 g42_4 hYa hYb hC1l hC0 hK2c hK2b hK3l hK3c hK4l hK4c
        rcases le_total (3 * Kepler.Text.h0 / 4 + 5 * hplus / 4) Y with hYc | hYc
        · exact leaf g43_0 g43_1 g43_2 g43_3 g43_4 hYc hYb hC1l hC0 hK2l hK2c hK3l hK3c hK4l hK4c
        · exact leaf g44_0 g44_1 g44_2 g44_3 g44_4 hYa hYc hC1l hC0 hK2l hK2c hK3l hK3c hK4l hK4c
      · exact leaf g45_0 g45_1 g45_2 g45_3 g45_4 hY0 hYa hC1l hC0 hK2l hK2a hK3l hK3a hK4l hK4a
  · rcases le_total (2 * Kepler.Text.h0) C1 with hC0 | hC0
    · rcases le_total (hminus + 1) K4 with hK4a | hK4a
      · exact leaf g0_0 g0_1 g0_2 g0_3 g0_4 hYl hY0 hC0 hC1h hK2l hK2u hK3l hK3u hK4a hK4u
      rcases le_total (hminus + 1) K3 with hK3a | hK3a
      · exact leaf g1_0 g1_1 g1_2 g1_3 g1_4 hYl hY0 hC0 hC1h hK2l hK2u hK3a hK3u hK4l hK4a
      rcases le_total (hminus + 1) K2 with hK2a | hK2a
      · exact leaf g2_0 g2_1 g2_2 g2_3 g2_4 hYl hY0 hC0 hC1h hK2a hK2u hK3l hK3a hK4l hK4a
      · exact leaf g3_0 g3_1 g3_2 g3_3 g3_4 hYl hY0 hC0 hC1h hK2l hK2a hK3l hK3a hK4l hK4a
    · rcases le_total (hminus + 1) K4 with hK4a | hK4a
      · exact leaf g4_0 g4_1 g4_2 g4_3 g4_4 hYl hY0 hC1l hC0 hK2l hK2u hK3l hK3u hK4a hK4u
      rcases le_total (hminus + 1) K3 with hK3a | hK3a
      · exact leaf g5_0 g5_1 g5_2 g5_3 g5_4 hYl hY0 hC1l hC0 hK2l hK2u hK3a hK3u hK4l hK4a
      rcases le_total (hminus + 1) K2 with hK2a | hK2a
      · exact leaf g6_0 g6_1 g6_2 g6_3 g6_4 hYl hY0 hC1l hC0 hK2a hK2u hK3l hK3a hK4l hK4a
      · exact leaf g7_0 g7_1 g7_2 g7_3 g7_4 hYl hY0 hC1l hC0 hK2l hK2a hK3l hK3a hK4l hK4a

theorem real_model_ox3q1h_merge (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hox : ox3q1hP25) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V)
    (h1 : u1 ∈ V) (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ((Set.ncard (s_leaf V [u0, u1]) = 4 ∧ ∃ i, cc_4 V u0 u1 f i ∧
        2 * hminus ≤ dist (f i) (f (i + 1)) ∧
          dist (f i) (f (i + 1)) ≤ 2 * hplus ∧
        cc_4 V u0 u1 f (i + 1) ∧
          (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
          dist u0 (f (i + 1 + 1)) < 2 * hminus ∧
          dist u1 (f (i + 1 + 1)) < 2 * hminus ∧
          dist (f (i + 1)) (f (i + 1 + 1)) < 2 * hminus ∧
        cc_4 V u0 u1 f (i + 2) ∧
          (dist u0 (f (i + 2)) < 2 * hminus ∧ dist u1 (f (i + 2)) < 2 * hminus) ∧
          dist u0 (f (i + 2 + 1)) < 2 * hminus ∧
          dist u1 (f (i + 2 + 1)) < 2 * hminus ∧
          dist (f (i + 2)) (f (i + 2 + 1)) < 2 * hminus ∧
        cc_4 V u0 u1 f (i + 3) ∧
          (dist u0 (f (i + 3)) < 2 * hminus ∧ dist u1 (f (i + 3)) < 2 * hminus) ∧
          dist u0 (f (i + 3 + 1)) < 2 * hminus ∧
          dist u1 (f (i + 3 + 1)) < 2 * hminus ∧
          dist (f (i + 3)) (f (i + 3 + 1)) < 2 * hminus) →
      0 ≤ ∑ i ∈ Finset.Icc 0 (n - 1), gg_mcell V f u0 u1 i) := by
  rintro ⟨hcard, i, h4i, hC1l, hC1h, h4i1, hdA, _, _, hK4h, h4i2, hdG, _, _, hK3h,
    h4i3, hdJ, hdK1, hdK2, hK2h⟩
  have hn4 : n = 4 := by have := hsize.2; omega
  subst hn4
  set Y := dist u0 u1 with hYdef; set C1 := dist (f i) (f (i + 1)) with hC1def
  set K2 := dist (f (i + 3)) (f (i + 3 + 1)) with hK2def
  set K3 := dist (f (i + 2)) (f (i + 2 + 1)) with hK3def
  set K4 := dist (f (i + 1)) (f (i + 1 + 1)) with hK4def
  set a12 := dist u0 (f i) with ha12; set a14 := dist u0 (f (i + 1)) with ha14
  set a23 := dist u0 (f (i + 3)) with ha23; set a34 := dist u0 (f (i + 2)) with ha34
  set b12 := dist u1 (f i) with hb12; set b14 := dist u1 (f (i + 1)) with hb14
  set b23 := dist u1 (f (i + 3)) with hb23; set b34 := dist u1 (f (i + 2)) with hb34
  have hf4 : f (i + 3 + 1) = f i := hper i
  have hK2e : dist (f (i + 3)) (f i) = K2 := by rw [hK2def, hf4]
  have hm4i := MCELL4_DOMAIN V u0 u1 w0 4 f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4i
  have hm4i1 := MCELL4_DOMAIN V u0 u1 w0 4 f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4i1
  have hm4i2 := MCELL4_DOMAIN V u0 u1 w0 4 f (i + 2) hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4i2
  have hm4i3 := MCELL4_DOMAIN V u0 u1 w0 4 f (i + 3) hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4i3
  have ha12l : 2 ≤ a12 := by rw [ha12, ← hf4]; exact hm4i3.2.2.2.2.1
  have hb12l : 2 ≤ b12 := by rw [hb12, ← hf4]; exact hm4i3.2.2.2.2.2.2.2.2.2.2.1
  have ha12h : a12 < 2 * hminus := by rw [ha12, ← hf4]; exact hdK1
  have hb12h : b12 < 2 * hminus := by rw [hb12, ← hf4]; exact hdK2
  have eβ := GG_MCELL_BETA V u0 u1 w0 4 f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4i
    ⟨ha12h, hb12h⟩ hdA.1 hdA.2 ⟨hC1l, hC1h⟩ hr
  have e4 := GG_MCELL_QUARTER V u0 u1 w0 4 f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey h4i1
    hdA hdG.1 hdG.2 hK4h hr
  have e3 := GG_MCELL_QUARTER V u0 u1 w0 4 f (i + 1 + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey h4i2
    hdG hdJ.1 hdJ.2 hK3h hr
  have e2 := GG_MCELL_QUARTER V u0 u1 w0 4 f (i + 2 + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey h4i3
    hdJ hdK1 hdK2 hK2h hr
  have hr4 : Finset.range 4 = Finset.Icc 0 3 := by ext; simp; omega
  have hsum4 : ∀ g : ℕ → ℝ, ∑ x ∈ Finset.Icc i (i + 3), g x =
      g i + g (i + 1) + g (i + 1 + 1) + g (i + 2 + 1) := fun g => by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
  have hsuma := real_model_sum_azim V u0 u1 w0 4 f hnl hn hp hs hsize h0 h1 hper hnc hcey hr
  rw [← hr4, ← periodic_sum (real_periodic_data V u0 u1 f 4 hper).1 (by norm_num) i,
    show 4 - 1 + i = i + 3 by omega, hsum4,
    c_4_azim_mcell_dih_y V u0 u1 w0 4 f i hn hp hs hsize h0 h1 hper hnc hcey hr h4i,
    c_4_azim_mcell_dih_y V u0 u1 w0 4 f (i + 1) hn hp hs hsize h0 h1 hper hnc hcey hr h4i1,
    c_4_azim_mcell_dih_y V u0 u1 w0 4 f (i + 1 + 1) hn hp hs hsize h0 h1 hper hnc hcey hr h4i2,
    c_4_azim_mcell_dih_y V u0 u1 w0 4 f (i + 2 + 1) hn hp hs hsize h0 h1 hper hnc hcey hr h4i3]
      at hsuma
  simp only [hf4] at hsuma
  rw [← hYdef, ← ha12, ← ha14, ← ha23, ← ha34, ← hb12, ← hb14, ← hb23, ← hb34, ← hC1def,
    ← hK3def, ← hK4def, hK2e] at hsuma
  have hdih : dihY Y a12 a14 C1 b14 b12 + dihY Y a23 a12 K2 b12 b23 +
      dihY Y a34 a23 K3 b23 b34 + dihY Y a14 a34 K4 b34 b14 = 2 * Real.pi := by linarith only
        [hsuma]
  rw [← hr4, ← periodic_sum (real_periodic_data V u0 u1 f 4 hper).2.1 (by norm_num) i,
    show 4 - 1 + i = i + 3 by omega, hsum4, eβ, e4, e3, e2]
  simp only [hf4]
  rw [← hYdef, ← ha12, ← ha14, ← ha23, ← ha34, ← hb12, ← hb14, ← hb23, ← hb34, ← hC1def,
    ← hK3def, ← hK4def, hK2e]
  change 0 ≤ gamma4fgcy Y a12 a14 C1 b14 b12 lmfun / 2 + bump (Y / 2) - bump (C1 / 2) +
    gamma4fgcy Y a14 a34 K4 b34 b14 lmfun + gamma4fgcy Y a34 a23 K3 b23 b34 lmfun +
    gamma4fgcy Y a23 a12 K2 b12 b23 lmfun
  have hYl := hm4i.1; have hYh := hm4i.2.1
  have hK2l := hm4i3.2.2.2.2.2.2.1; have hK2u := hK2h.le
  have hK3l := hm4i2.2.2.2.2.2.2.1; have hK3u := hK3h.le
  have hK4l := hm4i1.2.2.2.2.2.2.1; have hK4u := hK4h.le
  exact ox3q1h_box_bound hox hYl hYh hC1l hC1h hK2l hK2u hK3l hK3u hK4l hK4u
    ha12l ha12h hb12l hb12h hm4i.2.2.2.2.1 hdA.1 hm4i.2.2.2.2.2.2.2.2.2.2.1 hdA.2
    hm4i3.2.2.1 hdJ.1 hm4i3.2.2.2.2.2.2.2.2.1 hdJ.2
    hm4i2.2.2.1 hdG.1 hm4i2.2.2.2.2.2.2.2.2.1 hdG.2 hdih

theorem p25m_dihY_rev (a b c d e f : ℝ) : dihY a b c d e f = dihY a f e d c b :=
  p25w4_dihY_sym26 a b c d e f

private theorem p25m_cc3_wit_of {V : Set V3} {a b c : V3} (hp : Packing V) (hs : saturated V)
    (hleaf : leaf V [a, b, c]) (hk3 : ccKe V [a, b, c] = 3) :
    ccKe V [a, b, c] = 3 ∧ leaf V [a, b, c] ∧ barV V 3 (ccUh V [a, b, c]) ∧
      ccUh V [a, b, c] = [(ccUh V [a, b, c]).getD 0 0, (ccUh V [a, b, c]).getD 1 0,
        (ccUh V [a, b, c]).getD 2 0, (ccUh V [a, b, c]).getD 3 0] ∧
      (ccUh V [a, b, c]).getD 0 0 = a ∧ (ccUh V [a, b, c]).getD 1 0 = b ∧
      (ccUh V [a, b, c]).getD 2 0 = c ∧
      ccCell V [a, b, c] = mcell 3 V (ccUh V [a, b, c]) ∧
      ¬ nullSet (ccCell V [a, b, c]) := by
  have hspec := Classical.choose_spec (cc_uh_exists V [a, b, c]) hp hs hleaf
  have hlist := LIST_OF_CC_UH (V := V) (ul := [a, b, c]) hs hp hleaf
  have htrI : truncateSimplex 2 (ccUh V [a, b, c]) = [a, b, c] := hspec.2.1
  rw [hlist, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2] at htrI
  obtain ⟨e0, e12⟩ := List.cons.inj htrI
  obtain ⟨e1, e2t⟩ := List.cons.inj e12
  obtain ⟨e2, -⟩ := List.cons.inj e2t
  exact ⟨hk3, hleaf, hspec.1, hlist, e0, e1, e2, by unfold ccCell; rw [hk3],
    CC_CELL_NOT_NULLSET hp hs hleaf⟩

theorem p25m_cc3_wit (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    ccKe V [u0, u1, f i] = 3 ∧
      leaf V [u0, u1, f i] ∧
      barV V 3 (ccUh V [u0, u1, f i]) ∧
      ccUh V [u0, u1, f i] =
        [(ccUh V [u0, u1, f i]).getD 0 0, (ccUh V [u0, u1, f i]).getD 1 0,
          (ccUh V [u0, u1, f i]).getD 2 0, (ccUh V [u0, u1, f i]).getD 3 0] ∧
      (ccUh V [u0, u1, f i]).getD 0 0 = u0 ∧
      (ccUh V [u0, u1, f i]).getD 1 0 = u1 ∧
      (ccUh V [u0, u1, f i]).getD 2 0 = f i ∧
      ccCell V [u0, u1, f i] = mcell 3 V (ccUh V [u0, u1, f i]) ∧
      ¬ nullSet (ccCell V [u0, u1, f i]) :=
  p25m_cc3_wit_of hp hs (LEAF_RANK_S_LEAF V [u0, u1] w0 n f i hr).1
    (NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i hp hs hr hnc rfl hn
      hno4).2.1

theorem p25m_cc3_wit_b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    ccKe V [u1, u0, f (i + 1)] = 3 ∧
      leaf V [u1, u0, f (i + 1)] ∧
      barV V 3 (ccUh V [u1, u0, f (i + 1)]) ∧
      ccUh V [u1, u0, f (i + 1)] =
        [(ccUh V [u1, u0, f (i + 1)]).getD 0 0, (ccUh V [u1, u0, f (i + 1)]).getD 1 0,
          (ccUh V [u1, u0, f (i + 1)]).getD 2 0, (ccUh V [u1, u0, f (i + 1)]).getD 3 0] ∧
      (ccUh V [u1, u0, f (i + 1)]).getD 0 0 = u1 ∧
      (ccUh V [u1, u0, f (i + 1)]).getD 1 0 = u0 ∧
      (ccUh V [u1, u0, f (i + 1)]).getD 2 0 = f (i + 1) ∧
      ccCell V [u1, u0, f (i + 1)] = mcell 3 V (ccUh V [u1, u0, f (i + 1)]) ∧
      ¬ nullSet (ccCell V [u1, u0, f (i + 1)]) :=
  p25m_cc3_wit_of hp hs
    ((S_LEAF_SYM V u0 u1 hp hs ▸ LEAF_RANK_S_LEAF V [u0, u1] w0 n f (i + 1) hr).1)
    (NO_4CELL_IMP_K3 V (wedgeGe u0 u1 (f i) (f (i + 1))) [u0, u1] w0 n f i hp hs hr hnc rfl hn
      hno4).1

theorem mcell3_gammaX_gamma3f (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (_hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    gammaX V (ccCell V [u0, u1, f i]) lmfun =
      gamma3f (dist u0 u1) (dist u0 (f i)) (dist u1 (f i)) (Real.sqrt 2) lmfun := by
  obtain ⟨-, -, hbar, hlist, e0, e1, e2, hcell, hnn⟩ :=
    p25m_cc3_wit V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hres := gammaX_gamma3f (V := V) (X := ccCell V [u0, u1, f i]) (ul := ccUh V [u0, u1, f i])
    _ _ _ _ (y4 := dist u1 (f i)) (y5 := dist u0 (f i)) (y6 := dist u0 u1)
    hs hp hbar hcell hnn hlist (by rw [e1, e2]) (by rw [e0, e2]) (by rw [e0, e1])
  exact hres.2.2.2.2.2.2.2.trans (((mi_gamma3f_sym _ _ _).2.trans (mi_gamma3f_sym _ _ _).2).trans
    (mi_gamma3f_sym _ _ _).1)

theorem mcell3_dihX_dih_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    dihX V (ccCell V [u0, u1, f i]) (u0, u1) =
      dihY (dist u0 u1) (dist u0 (f i)) (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
        (dist u1 (f i)) := by
  obtain ⟨-, -, hbar, hlist, e0, e1, e2, hcell, hnn⟩ :=
    p25m_cc3_wit V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hres := gammaX_gamma3f (V := V) (X := ccCell V [u0, u1, f i]) (ul := ccUh V [u0, u1, f i])
    _ _ _ _ (y4 := dist u1 (f i)) (y5 := dist u0 (f i)) (y6 := dist u0 u1)
    hs hp hbar hcell hnn hlist (by rw [e1, e2]) (by rw [e0, e2]) (by rw [e0, e1])
  have dX := hres.2.2.2.2.1; rw [e0, e1] at dX
  rw [dX]; exact p25m_dihY_rev _ _ _ _ _ _

theorem mcell3_gammaXb_gamma3f (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (_hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun =
      gamma3f (dist u0 u1) (dist u0 (f (i + 1))) (dist u1 (f (i + 1)))
        (Real.sqrt 2) lmfun := by
  obtain ⟨-, -, hbarB, hlistB, e0, e1, e2, hcellB, hnnB⟩ :=
    p25m_cc3_wit_b V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hres := gammaX_gamma3f (V := V) (X := ccCell V [u1, u0, f (i + 1)])
    (ul := ccUh V [u1, u0, f (i + 1)]) _ _ _ _
    (y4 := dist u0 (f (i + 1))) (y5 := dist u1 (f (i + 1))) (y6 := dist u1 u0)
    hs hp hbarB hcellB hnnB hlistB (by rw [e1, e2]) (by rw [e0, e2]) (by rw [e0, e1])
  have hx := hres.2.2.2.2.2.2.2; rw [dist_comm u1 u0] at hx
  exact hx.trans ((mi_gamma3f_sym _ _ _).2.trans (mi_gamma3f_sym _ _ _).2)

theorem mcell3_dihXb_dih_y (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [u0, u1] w0 n f) (hnc : ¬ Collinear3 u0 u1 w0)
    (_hcey : criticalEdgeY (dist u0 u1)) (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (hn : 1 < n) (hno4 : ¬ cc_4 V u0 u1 f i) :
    dihX V (ccCell V [u1, u0, f (i + 1)]) (u0, u1) =
      dihY (dist u0 u1) (dist u0 (f (i + 1))) (Real.sqrt 2) (Real.sqrt 2)
        (Real.sqrt 2) (dist u1 (f (i + 1))) := by
  obtain ⟨-, hleafB, hbarB, hlistB, e0, e1, e2, hcellB, hnnB⟩ :=
    p25m_cc3_wit_b V u0 u1 w0 n f i hp hs hr hnc hn hno4
  have hu0ne : u0 ≠ u1 := fun h => hnc (collinear3_of_eq h.symm)
  have hVX : VX V (ccCell V [u1, u0, f (i + 1)]) = {u1, u0, f (i + 1)} := by
    rw [HDTFNFZ (v := u0) hs hp hbarB hcellB hnnB, hcellB,
      LEPJBDJ V _ 3 hs hp hbarB (by omega) (by omega) (fun h0 => hnnB (by rw [hcellB, h0]; exact
        measure_empty)),
      hlistB, (TRUNCATE_SIMPLEX_EXPLICIT_2 _ _ _ _).2, e0, e1, e2]
    ext; simp
  have dSymm := DIHX_SYM V (ccCell V [u1, u0, f (i + 1)]) u0 u1 hp hs (CC_CELL_IN_MCELL_SET hs hp
    hleafB)
    ⟨u0, u1, rfl, hVX ▸ by simp, hVX ▸ by simp, hu0ne⟩
  have hres := gammaX_gamma3f (V := V) (X := ccCell V [u1, u0, f (i + 1)])
    (ul := ccUh V [u1, u0, f (i + 1)]) _ _ _ _
    (y4 := dist u0 (f (i + 1))) (y5 := dist u1 (f (i + 1))) (y6 := dist u1 u0)
    hs hp hbarB hcellB hnnB hlistB (by rw [e1, e2]) (by rw [e0, e2]) (by rw [e0, e1])
  have dXB := hres.2.2.2.2.1; rw [e0, e1] at dXB
  rw [dSymm, dXB, dist_comm u1 u0]

theorem MCELL3_EDGE_EXPLICIT (V : Set V3) (u0 u1 u2 u3 : V3) (hp : Packing V)
    (hs : saturated V) (hn : ¬ nullSet (mcell3 V [u0, u1, u2, u3]))
    (hb : barV V 3 [u0, u1, u2, u3]) :
    edgeX V (mcell3 V [u0, u1, u2, u3]) = {{u0, u1}, {u0, u2}, {u1, u2}} := by
  have hv0 : voronoiNondg V [u0] := hb.2 _ ⟨⟨[u1, u2, u3], rfl⟩, by simp⟩
  have hv1 : voronoiNondg V [u0, u1] := hb.2 _ ⟨⟨[u2, u3], rfl⟩, by simp⟩
  have hv2 : voronoiNondg V [u0, u1, u2] := hb.2 _ ⟨⟨[u3], rfl⟩, by simp⟩
  have hd01 : u0 ≠ u1 := fun h => p25m_vn_contra hv1 hv0 (by rw [← h]; ext; simp) rfl
  have hd02 : u0 ≠ u2 := fun h => p25m_vn_contra hv2 hv1 (by rw [← h]; ext; simp; tauto) rfl
  have hd12 : u1 ≠ u2 := fun h => p25m_vn_contra hv2 hv1 (by rw [← h]; ext; simp) rfl
  have hVX : VX V (mcell3 V [u0, u1, u2, u3]) = {u0, u1, u2} := by
    change VX V (mcell 3 V [u0, u1, u2, u3]) = {u0, u1, u2}
    rw [HDTFNFZ (v := u0) (k := 3) hs hp hb rfl hn,
      LEPJBDJ V _ 3 hs hp hb (by omega) (by omega)
        (fun h0 => hn (by change nullSet (mcell 3 V _); rw [h0]; exact measure_empty)),
      (TRUNCATE_SIMPLEX_EXPLICIT_2 u0 u1 u2 u3).2]
    ext; simp
  ext e; simp only [edgeX, Set.mem_ofPred_eq, hVX]
  constructor
  · rintro ⟨a, b, rfl, ha, hb, hab⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact absurd rfl hab | simp [Set.pair_eq_pair_iff]
  · rintro (rfl | rfl | rfl)
    · exact ⟨u0, u1, rfl, by simp, by simp, hd01⟩
    · exact ⟨u0, u2, rfl, by simp, by simp, hd02⟩
    · exact ⟨u1, u2, rfl, by simp, by simp, hd12⟩

theorem p25w6_weight3_core (V : Set V3) (u0 u1 v1 v2 : V3)
    (hp : Packing V) (hs : saturated V)
    (hnu : ¬ nullSet (mcell3 V [u0, u1, v1, v2]))
    (_hcey : criticalEdgeY (dist u0 u1))
    (he : {u0, u1} ∈ edgeX V (mcell3 V [u0, u1, v1, v2]))
    (hb : barV V 3 [u0, u1, v1, v2]) :
    criticalWeight V (mcell3 V [u0, u1, v1, v2]) =
      1 / (wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1)) := by
  classical
  have hv01 : voronoiNondg V [u0, u1] := hb.2 _ ⟨⟨[v1, v2], rfl⟩, by simp⟩
  have hv012 : voronoiNondg V [u0, u1, v1] := hb.2 _ ⟨⟨[v2], rfl⟩, by simp⟩
  have h01 : u0 ≠ u1 := fun h => by
    subst h; obtain ⟨a, b, hpe, -, -, hne⟩ := he
    rcases Set.pair_eq_pair_iff.mp hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl
  have h02 : u0 ≠ v1 := fun h => p25m_vn_contra hv012 hv01 (by rw [← h]; ext; simp; tauto) rfl
  have h12 : u1 ≠ v1 := fun h => p25m_vn_contra hv012 hv01 (by rw [← h]; ext; simp) rfl
  have hE := MCELL3_EDGE_EXPLICIT V u0 u1 v1 v2 hp hs hnu hb
  let B := criticalEdgeX V (mcell3 V [u0, u1, v1, v2])
  have hEdge : ∀ {a b : V3}, a ≠ b → ({a, b} : Set V3) ∈ edgeX V (mcell3 V [u0, u1, v1, v2]) →
      (({a, b} : Set V3) ∈ B ↔ criticalEdgeY (dist a b)) := fun {a b} hab hmem => by
    constructor
    · rintro ⟨p, q, hpg, -, hlo, hhi⟩
      rcases Set.pair_eq_pair_iff.mp hpg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [HL_2] at hlo hhi; exact ⟨by linarith, by linarith⟩
      · rw [HL_2, dist_comm] at hlo hhi; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨a, b, rfl, hmem, by rw [HL_2]; linarith, by rw [HL_2]; linarith⟩
  have hsub3 : B ⊆ {{u0, u1}, {u0, v1}, {u1, v1}} := fun _ ⟨_, _, _, hEd, _, _⟩ => hE ▸ hEd
  have hBfin : B.Finite := (Set.toFinite _).subset hsub3
  have step : ∀ (e : Set V3) (S : Set (Set V3)), e ∉ S →
      (insert e S ∩ B).ncard = (if e ∈ B then 1 else 0) + (S ∩ B).ncard := fun e S heS => by
    rw [CARD_INSERT_INTER e S B hBfin]; simp only [heS, not_false_eq_true, and_true]; split_ifs <;>
      omega
  have step1 : ({{u1, v1}} ∩ B).ncard = if ({u1, v1} : Set V3) ∈ B then 1 else 0 := by
    rw [show ({{u1, v1}} : Set (Set V3)) = insert {u1, v1} ∅ by ext; simp, step _ _ (by simp)]; simp
  have hnc : B.ncard = wtcount3Y (dist u0 u1) (dist u0 v1) (dist u1 v1) := by
    rw [show B = ({{u0, u1}, {u0, v1}, {u1, v1}} : Set (Set V3)) ∩ B from (Set.inter_eq_right.mpr
      hsub3).symm,
      step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h02, h12]),
      step _ _ (by simp [Set.pair_eq_pair_iff, eq_comm, h01, h02, h12]), step1,
      hEdge h01 (hE ▸ by simp), hEdge h02 (hE ▸ by simp), hEdge h12 (hE ▸ by simp)]
    unfold wtcount3Y; split_ifs <;> omega
  exact congrArg (fun x : ℕ => (1 : ℝ) / (x : ℝ)) hnc

private theorem p25w6_cc3_weight_wit {V : Set V3} {u0 u1 u2 : V3}
    (hp : Packing V) (hs : saturated V)
    (hlist : ccUh V [u0, u1, u2] =
      [(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0,
        (ccUh V [u0, u1, u2]).getD 2 0, (ccUh V [u0, u1, u2]).getD 3 0])
    (e0 : (ccUh V [u0, u1, u2]).getD 0 0 = u0)
    (e1 : (ccUh V [u0, u1, u2]).getD 1 0 = u1)
    (e2 : (ccUh V [u0, u1, u2]).getD 2 0 = u2)
    (hbar : barV V 3 (ccUh V [u0, u1, u2]))
    (hcell : ccCell V [u0, u1, u2] = mcell 3 V (ccUh V [u0, u1, u2]))
    (hnn : ¬ nullSet (ccCell V [u0, u1, u2]))
    (hcey : criticalEdgeY (dist u0 u1))
    (hd1 : dist u0 u2 < 2 * hminus) (hd2 : dist u1 u2 < 2 * hminus) :
    criticalWeight V (ccCell V [u0, u1, u2]) = 1 := by
  have hnu3' : ¬ nullSet (mcell3 V [(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0,
      (ccUh V [u0, u1, u2]).getD 2 0, (ccUh V [u0, u1, u2]).getD 3 0]) := by
    rw [← hlist, BumpP4.MCELL3, ← hcell]; exact hnn
  have hbar' := hlist ▸ hbar
  have he' := (MCELL3_EDGE_EXPLICIT V _ _ _ _ hp hs hnu3' hbar').symm ▸ Set.mem_insert _ _
  rw [hcell, ← BumpP4.MCELL3, hlist,
    p25w6_weight3_core V _ _ _ _ hp hs hnu3' (by rw [e0, e1]; exact hcey) he' hbar', e0, e1, e2]
  simp only [wtcount3Y, hcey, ↓reduceIte,
    show ¬ criticalEdgeY (dist u0 u2) from fun hc => not_lt.mpr hc.1 hd1,
    show ¬ criticalEdgeY (dist u1 u2) from fun hc => not_lt.mpr hc.1 hd2]
  norm_num

theorem critical_weight1a (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i)
    (hd : dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) :
    criticalWeight V (ccCell V [u0, u1, f i]) = 1 := by
  obtain ⟨-, -, hbar, hlist, e0, e1, e2, hcell, hnn⟩ := p25m_cc3_wit V u0 u1 w0 n f i hp hs hr hnc
    hn hno4
  exact p25w6_cc3_weight_wit hp hs hlist e0 e1 e2 hbar hcell hnn hcey hd.1 hd.2

theorem critical_weight1b (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (_hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (_hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (_h0 : u0 ∈ V) (_h1 : u1 ∈ V)
    (_hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f)
    (hno4 : ¬ cc_4 V u0 u1 f i)
    (hd : dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) :
    criticalWeight V (ccCell V [u1, u0, f (i + 1)]) = 1 := by
  obtain ⟨-, -, hbar, hlist, e0, e1, e2, hcell, hnn⟩ := p25m_cc3_wit_b V u0 u1 w0 n f i hp hs hr hnc
    hn hno4
  exact p25w6_cc3_weight_wit hp hs hlist e0 e1 e2 hbar hcell hnn (dist_comm u1 u0 ▸ hcey) hd.2 hd.1

theorem p25w8_rad2_x_eta_x (x1 x2 x3 x4 x5 x6 : ℝ)
    (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6)
    (hup : 0 < upsX x4 x5 x6) (hd : 0 < deltaX x1 x2 x3 x4 x5 x6) :
    etaX x4 x5 x6 ^ 2 ≤ rad2X x1 x2 x3 x4 x5 x6 := by
  rw [etaX, Real.sq_sqrt (div_pos (by positivity) hup).le, rad2X, div_le_div_iff₀ hup (by linarith)]
  have hid : rhoX x1 x2 x3 x4 x5 x6 * upsX x4 x5 x6 =
      (-x1*x4*x4 + x1*x4*x5 + x2*x4*x5 - x2*x5*x5 + x1*x4*x6 + x3*x4*x6
        + x2*x5*x6 + x3*x5*x6 - 2*x4*x5*x6 - x3*x6*x6) ^ 2 +
      4 * deltaX x1 x2 x3 x4 x5 x6 * (x4 * x5 * x6) := by simp only [rhoX, deltaX, upsX]; ring
  nlinarith [sq_nonneg (-x1*x4*x4 + x1*x4*x5 + x2*x4*x5 - x2*x5*x5 + x1*x4*x6 + x3*x4*x6
    + x2*x5*x6 + x3*x5*x6 - 2*x4*x5*x6 - x3*x6*x6)]

theorem p25w8_rad2_eta2 (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 ≤ y1) (h2 : 2 ≤ y2) (h6 : 2 ≤ y6)
    (h1' : y1 < 4) (h2' : y2 < 4) (h6' : y6 < 4)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    eta_y y1 y2 y6 ^ 2 < 2 := by
  have hup : 0 < upsX (y1 * y1) (y2 * y2) (y6 * y6) := by
    rw [show upsX (y1 * y1) (y2 * y2) (y6 * y6) =
      (y1 + y2 + y6) * (y1 + y2 - y6) * (y1 - y2 + y6) * (-y1 + y2 + y6) by unfold upsX; ring]
    exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
  have hd' : 0 < deltaX (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) := by
    rw [show deltaX (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) =
      deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) by unfold deltaX; ring]
    exact hd
  have hrad' : rad2X (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) < 2 := by
    rw [show rad2X (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6) =
      rad2X (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) by
        unfold rad2X; rw [show rhoX (y4*y4) (y5*y5) (y3*y3) (y1*y1) (y2*y2) (y6*y6) =
          rhoX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) by unfold rhoX; ring,
          show deltaX (y4*y4) (y5*y5) (y3*y3) (y1*y1) (y2*y2) (y6*y6) =
          deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) by unfold deltaX; ring]]
    exact hrad
  have heta := p25w8_rad2_x_eta_x (y4 * y4) (y5 * y5) (y3 * y3) (y1 * y1) (y2 * y2) (y6 * y6)
    (by positivity) (by positivity) (by positivity) hup hd'
  exact heta.trans_lt hrad'

theorem p25w8_g_quqya (hnl : pack_nonlinear_non_ox3q1h) (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1 : 2 * hminus ≤ y1) (h1' : y1 ≤ 2 * hplus)
    (h2 : 2 ≤ y2) (h2' : y2 < 2 * hminus)
    (h3 : 2 ≤ y3) (h3' : y3 < 2 * hminus)
    (h4 : 2 ≤ y4) (h4' : y4 < 2 * hminus)
    (h5 : 2 ≤ y5) (h5' : y5 < 2 * hminus)
    (h6 : 2 ≤ y6) (h6' : y6 < 2 * hminus)
    (hrad : rad2YP25 y1 y2 y3 y4 y5 y6 < 2) :
    0 ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun + gamma3f y1 y2 y6 (Real.sqrt 2) lmfun := by
  have h8 : ∀ y : ℝ, y < 2 * hminus → y ≤ Real.sqrt 8 := fun _ hy => hy.le.trans
    mi_two_hminus_le_sqrt8
  have hdelta := proj_bank_FWGKMBZ hnl y1 y2 y3 y4 y5 y6 h1 h1' h2 (h8 _ h2') h3 (h8 _ h3')
    h4 (h8 _ h4') h5 (h8 _ h5') h6 (h8 _ h6')
  have h2le : (2 : ℝ) ≤ y1 := mi_two_le_two_hminus.trans h1
  have h2hm4 : 2 * hminus < 4 := by linarith [mi_hminus_prop.2.1]
  have heta_lt : eta_y y1 y2 y6 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt <|
    p25w8_rad2_eta2 y1 y2 y3 y4 y5 y6 h2le h2 h6 (by linarith [show 2 * hplus < 4 by norm_num
      [hplus]])
      (by linarith) (by linarith) hrad hdelta
  have hg3 := cell3_from_ineq_thm (proj_cell3_bank hnl) y1 y2 y6 h2le h2 h6
    (h1'.trans mi_two_hplus_le_two_sqrt2) (h2'.le.trans mi_two_hminus_le_two_sqrt2)
    (h6'.le.trans mi_two_hminus_le_two_sqrt2) heta_lt
  have hFHa := proj_bank_FHBVYXZa hnl y1 y2 y3 y4 y5 y6 h1 h1' h2 h2'.le h3 h3'.le h4 h4'.le h5
    h5'.le h6 h6'.le
  have hFHb := proj_bank_FHBVYXZb hnl y1 y2 y3 y4 y5 y6 h1 h1' h2 h2'.le h3 h3'.le h4 h4'.le h5
    h5'.le h6 h6'.le
  by_cases he134 : eta_y y1 y2 y6 ^ 2 < 1.34 ^ 2
  · rcases hFHb with hg | hr | he
    · linarith
    · exact absurd hr (not_lt.mpr hrad.le)
    · linarith
  · rcases hFHa with hg | hr | he
    · linarith
    · exact absurd hr (not_lt.mpr hrad.le)
    · exact absurd he he134

theorem real_model_quqy (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f i ∧
            (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
            dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
            dist (f i) (f (i + 1)) < 2 * hminus) ∧
          ¬ cc_4 V u0 u1 f (i + 1)) →
      0 ≤ gg_mcell V f u0 u1 i +
        gammaX V (ccCell V [u0, u1, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u0, u1, f (i + 1)]) := by
  rintro i ⟨⟨h4, ⟨hd02, hd12⟩, hd03, hd13, hd4⟩, hno4'⟩
  obtain ⟨hb01, hb01', hb02, -, hb03, -, hb04, -, hb06, -, hb05, -, hrad, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 ⟨hd02, hd12⟩ hd03
    hd13 hd4 hr,
    critical_weight1a V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4' ⟨hd03,
      hd13⟩,
    mcell3_gammaX_gamma3f V u0 u1 w0 n f (i + 1) hnl hp hs hr hnc hcey hsize hn hno4', mul_one,
    p25w4_gamma4fgcy_sym23]
  exact p25w8_g_quqya hnl _ _ _ _ _ _ hb01 hb01' hb03 hd03 hb02 hd02 hb04 hd4 hb06 hd12 hb05 hd13
    (p25w4_rad2YP25_sym23 _ _ _ _ _ _ ▸ hrad)

theorem real_model_quqy_sym (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, ((cc_4 V u0 u1 f (i + 1) ∧
            (dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) ∧
            dist u0 (f (i + 1 + 1)) < 2 * hminus ∧
            dist u1 (f (i + 1 + 1)) < 2 * hminus ∧
            dist (f (i + 1)) (f (i + 1 + 1)) < 2 * hminus) ∧
          ¬ cc_4 V u0 u1 f i) →
      0 ≤ gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
          criticalWeight V (ccCell V [u1, u0, f (i + 1)]) +
        gg_mcell V f u0 u1 (i + 1) := by
  rintro i ⟨⟨h4, ⟨hd03, hd13⟩, hd04, hd14, hd34⟩, hno4⟩
  obtain ⟨hb01, hb01', hb02, -, hb03, -, hb04, -, hb06, -, hb05, -, hrad, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [critical_weight1b V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr hno4 ⟨hd03,
    hd13⟩,
    mcell3_gammaXb_gamma3f V u0 u1 w0 n f i hnl hp hs hr hnc hcey hsize hn hno4,
    GG_MCELL_QUARTER V u0 u1 w0 n f (i + 1) hnl hn hp hs hsize h0 h1 hper hnc hcey h4 ⟨hd03, hd13⟩
      hd04 hd14 hd34 hr,
    mul_one, add_comm]
  exact p25w8_g_quqya hnl _ _ _ _ _ _ hb01 hb01' hb02 hd03 hb03 hd04 hb04 hd34 hb05 hd14 hb06 hd13
    hrad

theorem real_model_azim1 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus →
      -0.0659 + 0.042 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  rintro i h4 ⟨⟨hd02, hd12⟩, hd03, hd13, hd23⟩
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 ⟨hd02, hd12⟩ hd03
    hd13 hd23 hr,
    c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
  have := proj_bank_QITNPEA5653753305 hnl _ _ _ _ _ _ hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le
    hd23lo hd23.le hd13lo hd13.le hd12lo hd12.le
  change -0.0659 + 0.042 * dihY _ _ _ _ _ _ ≤ gamma4fgcy _ _ _ _ _ _ lmfun; linarith

theorem real_model_gaz4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus →
      -0.0142852 + 0.00609451 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  rintro i h4 ⟨⟨hd02, hd12⟩, hd03, hd13, hd23⟩
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 ⟨hd02, hd12⟩ hd03
    hd13 hd23 hr,
    c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
  have := proj_bank_QITNPEA6206775865 hnl _ _ _ _ _ _ hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le
    hd23lo hd23.le hd13lo hd13.le hd12lo hd12.le
  change -0.0142852 + 0.00609451 * dihY _ _ _ _ _ _ ≤ gamma4fgcy _ _ _ _ _ _ lmfun; linarith

theorem real_model_gaz6 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
        dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
        dist (f i) (f (i + 1)) < 2 * hminus →
      0.161517 - 0.119482 * azim_mcell V f u0 u1 i ≤ gg_mcell V f u0 u1 i := by
  rintro i h4 ⟨⟨hd02, hd12⟩, hd03, hd13, hd23⟩
  obtain ⟨hlo1, hhi1, hd02lo, -, hd03lo, -, hd23lo, -, hd12lo, -, hd13lo, -, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [GG_MCELL_QUARTER V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4 ⟨hd02, hd12⟩ hd03
    hd13 hd23 hr,
    c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4]
  have := proj_bank_QITNPEA3848804089 hnl _ _ _ _ _ _ hlo1 hhi1 hd02lo hd02.le hd03lo hd03.le
    hd23lo hd23.le hd13lo hd13.le hd12lo hd12.le
  change 0.161517 - 0.119482 * dihY _ _ _ _ _ _ ≤ gamma4fgcy _ _ _ _ _ _ lmfun; linarith

theorem real_model_gamma_qx (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, cc_4 V u0 u1 f i →
      ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) →
      0 ≤ gg_mcell V f u0 u1 i := by
  intro i h4 hnot5
  obtain ⟨hlo1, hhi1, hd02lo, hd02lt, hd03lo, hd03lt, hd23lo, hd23lt, hd12lo, hd12lt,
    hd13lo, hd13lt, hrad2lt, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  by_cases hbeta : criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
      dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus
  · obtain ⟨hd4c, hd02s, hd12s, hd03s, hd13s⟩ := hbeta
    rw [GG_MCELL_BETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
      ⟨hd02s, hd12s⟩ hd03s hd13s hd4c hr]
    rcases proj_bank_GLFVCVK4a8328676778 hnl _ _ _ _ _ _ hlo1 hhi1 hd02lo hd02s.le hd03lo hd03s.le
        hd4c.1 hd4c.2 hd13lo hd13s.le hd12lo hd12s.le with h | h
    · change 0 ≤ gamma4fgcy _ _ _ _ _ _ lmfun / 2 + bump _ - bump _
      unfold betaBumpForceY at h; linarith
    · exact absurd h (not_lt.mpr hrad2lt.le)
  · rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
      (fun hc => hbeta ⟨hc.2.2.2, hc.1.1, hc.1.2, hc.2.1, hc.2.2.1⟩) hr]
    have hwt1 : 0 < wtcount6Y (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1)))
        (dist (f i) (f (i + 1))) (dist u1 (f (i + 1))) (dist u1 (f i)) := by
      simp [wtcount6Y, wtcount3Y, hcey]
    have hle8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := fun _ hq => by
      rw [mi_sqrt8_eq]; exact hq.le
    rcases proj_bank_GLFVCVK4 hnl _ _ _ _ _ _ hlo1 hhi1 hd02lo (hle8 _ hd02lt) hd03lo (hle8 _
      hd03lt)
        hd23lo (hle8 _ hd23lt) hd13lo (hle8 _ hd13lt) hd12lo (hle8 _ hd12lt) with h | hnorm | h
    · exact (div_pos h (by exact_mod_cast hwt1)).le
    · exfalso
      obtain ⟨h12lo, h12hi, -⟩ := mi_hminus_prop
      have hhmhp : 0 < hplus - hminus := by rw [show hplus = 1.3254 from rfl]; linarith
      unfold norm2hh at hnorm
      have bnd : ∀ x : ℝ, 2 ≤ x → (x - 2) ^ 2 < (hplus - hminus) ^ 2 → x < 2 * hminus := fun x hx hs
        => by
        have := (sq_le_sq₀ (by linarith) hhmhp.le).mp hs.le
        rw [show hplus = 1.3254 from rfl] at this; linarith
      have n0 := sq_nonneg (dist u0 u1 - hminus - hplus)
      have n1 := sq_nonneg (dist u0 (f i) - 2); have n2 := sq_nonneg (dist u1 (f i) - 2)
      have n3 := sq_nonneg (dist u0 (f (i + 1)) - 2); have n4 := sq_nonneg (dist u1 (f (i + 1)) - 2)
      have n5 := sq_nonneg (dist (f i) (f (i + 1)) - 2)
      exact hnot5 ⟨bnd _ hd02lo (by linarith), bnd _ hd12lo (by linarith),
        bnd _ hd03lo (by linarith), bnd _ hd13lo (by linarith), bnd _ hd23lo (by linarith)⟩
    · exact absurd h (not_lt.mpr hrad2lt.le)

theorem real_model_g_qxd (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hsize : HasSizeP25 (s_leaf V [u0, u1]) n) (h0 : u0 ∈ V) (h1 : u1 ∈ V)
    (hper : periodic f n) (hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    ∀ i, (cc_4 V u0 u1 f i ∧
        ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
            dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
            dist (f i) (f (i + 1)) < 2 * hminus)) →
      2.3 < azim_mcell V f u0 u1 i → 0.0057 ≤ gg_mcell V f u0 u1 i := by
  rintro i ⟨h4, -⟩ hazim
  obtain ⟨hlo1, hhi1, hd02lo, hd02lt, hd03lo, hd03lt, hd23lo, hd23lt, hd12lo, hd12lt,
    hd13lo, hd13lt, -, -⟩ :=
    MCELL4_DOMAIN V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey hr h4
  rw [c_4_azim_mcell_dih_y V u0 u1 w0 n f i hn hp hs hsize h0 h1 hper hnc hcey hr h4] at hazim
  set y1 := dist u0 u1; set y2 := dist u0 (f i); set y3 := dist u0 (f (i + 1))
  set y4 := dist (f i) (f (i + 1)); set y5 := dist u1 (f (i + 1)); set y6 := dist u1 (f i)
  have hle8 : ∀ q : ℝ, q < 2 * Real.sqrt 2 → q ≤ Real.sqrt 8 := fun _ hq => by
    rw [mi_sqrt8_eq]; exact hq.le
  have b2 := hle8 _ hd02lt; have b3 := hle8 _ hd03lt; have b4 := hle8 _ hd23lt
  have b5 := hle8 _ hd13lt; have b6 := hle8 _ hd12lt
  have hd23big : 2 * hplus < y4 := by
    by_contra hcon; push Not at hcon
    linarith [proj_bank_BIXPCGW1738910218a2 hnl y1 y2 y3 y4 y5 y6
      hlo1 hhi1 hd02lo b2 hd03lo b3 hd23lo hcon hd13lo b5 hd12lo b6]
  have hs2 : y2 < 2 * hminus := by
    by_contra hcon
    linarith [proj_bank_BIXPCGW7080972881a2 hnl y1 y2 y3 y4 y5 y6
      hlo1 hhi1 (not_lt.mp hcon) b2 hd03lo b3 hd23lo b4 hd13lo b5 hd12lo b6]
  have hs3 : y3 < 2 * hminus := by
    by_contra hcon
    have := proj_bank_BIXPCGW7080972881a2 hnl y1 y3 y2 y4 y6 y5
      hlo1 hhi1 (not_lt.mp hcon) b3 hd02lo b2 hd23lo b4 hd12lo b6 hd13lo b5
    rw [← p25w4_dihY_sym23 y1 y2 y3 y4 y5 y6] at this; linarith
  have hs5 : y5 < 2 * hminus := by
    by_contra hcon
    have := proj_bank_BIXPCGW7080972881a2 hnl y1 y5 y6 y4 y2 y3
      hlo1 hhi1 (not_lt.mp hcon) b5 hd12lo b6 hd23lo b4 hd02lo b2 hd03lo b3
    rw [← p25w4_dihY_sym23 y1 y6 y5 y4 y3 y2, ← p25w4_dihY_sym26 y1 y2 y3 y4 y5 y6] at this;
      linarith
  have hs6 : y6 < 2 * hminus := by
    by_contra hcon
    have := proj_bank_BIXPCGW7080972881a2 hnl y1 y6 y5 y4 y3 y2
      hlo1 hhi1 (not_lt.mp hcon) b6 hd13lo b5 hd23lo b4 hd03lo b3 hd02lo b2
    rw [← p25w4_dihY_sym26 y1 y2 y3 y4 y5 y6] at this; linarith
  have hnc4 : ¬ criticalEdgeY y4 := fun hc => not_lt.mpr hc.2 hd23big
  have hwt : wtcount6Y y1 y2 y3 y4 y5 y6 = 1 := by
    simp only [wtcount6Y, wtcount3Y, hcey, hnc4, ↓reduceIte,
      show ¬ criticalEdgeY y2 from fun hc => not_lt.mpr hc.1 hs2,
      show ¬ criticalEdgeY y3 from fun hc => not_lt.mpr hc.1 hs3,
      show ¬ criticalEdgeY y5 from fun hc => not_lt.mpr hc.1 hs5,
      show ¬ criticalEdgeY y6 from fun hc => not_lt.mpr hc.1 hs6]
  rw [GG_MCELL_NONBETA V u0 u1 w0 n f i hnl hn hp hs hsize h0 h1 hper hnc hcey h4
    (fun hc => hnc4 hc.2.2.2) hr, hwt]
  rcases proj_bank_BIXPCGW7274157868a hnl y1 y2 y3 y4 y5 y6 hlo1 hhi1 hd02lo hs2.le hd03lo hs3.le
      hd23big.le b4 hd13lo hs5.le hd12lo hs6.le with h | h
  · change 0.0057 ≤ gamma4fgcy _ _ _ _ _ _ lmfun / (1 : ℕ); norm_num; linarith
  · linarith

theorem wtcount6_y_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    wtcount6Y y1 y2 y3 y4 y5 y6 = wtcount6Y y1 y3 y2 y4 y6 y5 := by
  unfold wtcount6Y wtcount3Y; ring

theorem wtcount6_y_sym26 (y1 y2 y3 y4 y5 y6 : ℝ) :
    wtcount6Y y1 y2 y3 y4 y5 y6 = wtcount6Y y1 y6 y5 y4 y3 y2 := by
  unfold wtcount6Y wtcount3Y; ring

theorem beta_bumpA_y_sym23 (y1 y2 y3 y4 y5 y6 : ℝ) :
    beta_bumpA_yP25 y1 y2 y3 y4 y5 y6 = beta_bumpA_yP25 y1 y3 y2 y4 y6 y5 := by
  simp only [beta_bumpA_yP25]; ring

end Kepler.Text
end
