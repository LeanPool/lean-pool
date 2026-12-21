/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: CellWedge, WedgePrep
module

public import LeanPool.Kepler.Text.Packing.Ox3q1h.LeafOrder

/-!
# Cell-Wedge Classification and Boolean Model Data (`Kepler.Text.Packing.Ox3q1h.CellWedge`)

Classifies 3-cells and 4-cells occupying consecutive leaf wedges (`K4_CC_WIM`,
`K3_CC_WIM_ALT`, `NO_4CELL_IMP_K3`), links the spine cluster to `JSPEVYT_EXPLICIT`,
and proves the boolean model and preparation invariants (`cc_bool_model_data`,
`cc_prep_model_data`) for the periodic cell-cluster model `cc_data_v8`.
-/

@[expose] public section

/-! ### Section: `CellWedge` -/
section
namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

private theorem cw_ccCell_eq_mcell4 {V : Set V3} {ul : List V3} (hk : ccKe V ul = 4) :
    ccCell V ul = mcell4 V (ccUh V ul) := by
  change mcell (ccKe V ul) V (ccUh V ul) = _
  rw [hk]
  simp [mcell]

private theorem cw_bar_uh {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl : leaf V ul) : barV V 3 (ccUh V ul) :=
  ((Classical.choose_spec (cc_uh_exists V ul)) hp hs hl).1

private theorem cw_el_uh {V : Set V3} {a b c : V3} (hp : Packing V) (hs : saturated V)
    (hl : leaf V [a, b, c]) :
    elV (ccUh V [a, b, c]) 0 = a ∧ elV (ccUh V [a, b, c]) 1 = b ∧ elV (ccUh V [a, b, c]) 2 = c :=
  EL_CC_UH hp hs hl

private theorem cw_f_suc_pre {n : ℕ} {f : ℕ → V3} (hn : 1 < n) (hper : periodic f n) (i : ℕ) :
    f (i + (n - 1) + 1) = f i := by
  rw [show i + (n - 1) + 1 = i + n - 1 + 1 by omega]; exact F_SUC_PRE (by omega) hper i

private theorem cw_f_ne_shift {V : Set V3} {u0 u1 w0 : V3} {n d : ℕ} {f : ℕ → V3}
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (hd0 : 0 < d) (hdn : d < n) (i : ℕ) :
    f (i + d) ≠ f i := by
  intro heq
  have haz : azim u0 u1 (f i) (f (i + d)) = 0 := by rw [heq]; exact azim_self _ _ _
  exact MOD_INJ1_ALT_p25 (by omega) hdn (by omega) i
    ((LEAF_RANK_AZIM_INJ V [u0, u1] w0 n f i (i + d) hs hp (by omega) hnc hr).1 haz)

theorem LEAF_RANK4_CHI_MSB (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n) (_hi : i < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + 1)) := by
  have hlt := MCELL4_AZIM_LT_PI V ul w0 n f i hp hs hr hb hnc hn hnn hw
  have hnz : azim (elV ul 0) (elV ul 1) (f i) (f (i + 1)) ≠ 0 := fun hc => by
    have heq := (LEAF_RANK_AZIM_INJ V ul w0 n f i (i + 1) hs hp (by omega) hnc hr).mp hc
    exact MOD_INJ1_ALT_p25 (by omega) hn (by omega) i heq
  have hcol : ∀ k, ¬ Collinear3 0 (elV ul 1 - elV ul 0) (f k - elV ul 0) := fun k hc =>
    LEAF_RANK_COLLINEAR V [elV ul 0, elV ul 1] w0 n f k hp hs hr (p25h4_collinear3_zero_sub.mpr hc)
  obtain ⟨t, htpos, hsin⟩ := JBDNJJB (hcol i) (hcol (i + 1))
  have hspos : 0 < Real.sin (azim 0 (elV ul 1 - elV ul 0) (f i - elV ul 0)
      (f (i + 1) - elV ul 0)) := by
    rw [← azim_sub_self]
    exact Real.sin_pos_of_pos_of_lt_pi
      (lt_of_le_of_ne (azim_nonneg _ _ _ _) hnz.symm) hlt
  change 0 < (crossProduct ((elV ul 1 - elV ul 0 : V3) : Fin 3 → ℝ)
      ((f i - elV ul 0 : V3) : Fin 3 → ℝ)) ⬝ᵥ ((f (i + 1) - elV ul 0 : V3) : Fin 3 → ℝ)
  nlinarith [htpos, hspos, hsin]

theorem LEAF_RANK4_CHI_MSB_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V) (hb : barV V 3 ul)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hnn : ¬ nullSet (mcell4 V ul))
    (hw : mcell4 V ul ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) :
    0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + 1)) := by
  obtain ⟨j, hjlt, hfj, hfsj⟩ := PERIODIC_REDUCE_MOD (by omega)
    (LEAF_RANK_PERIODIC V ul w0 n f hr) i
  rw [hfj, hfsj]
  exact LEAF_RANK4_CHI_MSB V ul w0 n f j hp hs hb hr hnc hn hjlt hnn (hfj ▸ hfsj ▸ hw)

theorem CC_CELL_WEDGE_MATCH_UH (V : Set V3) (ul : List V3) (u0 u1 w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i j : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (he : ({u0, u1} : Set V3) = {elV ul 0, elV ul 1})
    (hw : ccCell V [u0, u1, f j] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)))
    (hk : ccKe V [u0, u1, f j] = 4) :
    ({f j, (ccUh V [u0, u1, f j]).getD 3 0} : Set V3) = {f i, f (i + 1)} := by
  have hswap := Set.pair_eq_pair_iff.mp he
  have hleafj : leaf V [elV ul 0, elV ul 1, f j] :=
    s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f j hr)
  have hlL : leaf V [u0, u1, f j] := by
    rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hleafj
    · exact (ZASUVOR hp hs hleafj).1
  have hcc := cw_ccCell_eq_mcell4 hk
  have hnncc : ¬ nullSet (mcell4 V (ccUh V [u0, u1, f j])) := hcc ▸ CC_CELL_NOT_NULLSET hp hs hlL
  obtain ⟨e0, e1, e2⟩ := cw_el_uh hp hs hlL
  have hst : ({elV ul 0, elV ul 1} : Set V3) ∈ edgeX V (mcell4 V (ccUh V [u0, u1, f j])) := by
    have h9 := STEM_EDGEX (V := V) (ul := [u0, u1, f j]) hp hs hlL
    change ({elV (ccUh V [u0, u1, f j]) 0, elV (ccUh V [u0, u1, f j]) 1} : Set V3) ∈ _ at h9
    rw [e0, e1, hcc] at h9; rwa [← he]
  obtain ⟨vl, hbarvl, hv0, hv1, hcarr⟩ :=
    MCELL4_EDGE_FIRST hs hp (cw_bar_uh hp hs hlL) hst
  have hv0' : elV vl 0 = elV ul 0 := hv0.symm
  have hv1' : elV vl 1 = elV ul 1 := hv1.symm
  have hnn : ¬ nullSet (mcell4 V vl) := hcarr ▸ hnncc
  have hr' : leaf_rank V [elV vl 0, elV vl 1] w0 n f := by rw [hv0', hv1']; exact hr
  have hnc0 : ¬ Collinear3 (elV vl 0) (elV vl 1) w0 := by rw [hv0', hv1']; exact hnc
  have hwvl : mcell4 V vl ⊆ wedgeGe (elV vl 0) (elV vl 1) (f i) (f (i + 1)) := by
    rw [hv0', hv1', ← hcarr, ← hcc]; exact hw
  have hfi := MCELL4_FI V vl w0 n f i hp hs hr' hbarvl hnc0 hn hnn hwvl
  have hfiel := MCELL4_FI_EL V vl w0 n f i hp hs hr' hbarvl hnc0 hn hnn hwvl
  have hsett : ((ccUh V [u0, u1, f j]).toFinset : Set V3) =
      ({u0, u1, f j, (ccUh V [u0, u1, f j]).getD 3 0} : Set V3) := by
    rw [SET_OF_LIST_CC_UH hs hp hlL]
    change ({elV _ 0, elV _ 1, elV _ 2, _} : Set V3) = _
    rw [e0, e1, e2]
  have hinds : ¬ affineDependent ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3) := fun haff =>
    hnn (hfi.symm ▸ p25h4_coplanar_hull_null (p25g_affdep4_coplanar haff))
  have hindt : ¬ affineDependent ((ccUh V [u0, u1, f j]).toFinset : Set V3) := fun haff =>
    hnncc (by rw [← hcc, CC_CELL4 hp hs hlL hk, hsett]
              exact p25h4_coplanar_hull_null (p25g_affdep4_coplanar (hsett ▸ haff)))
  have hseteq : ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3) =
      ((ccUh V [u0, u1, f j]).toFinset : Set V3) :=
    (CONVEX_HULL_EQ_EQ_SET_EQ _ _ hinds hindt).mp (by rw [← hfi, ← hcarr, ← hcc, CC_CELL4 hp hs hlL
      hk])
  have hB : ({u0, u1, f i, f (i + 1)} : Set V3) = {elV vl 0, elV vl 1, f i, f (i + 1)} := by
    ext q; rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hv0', hv1', or_left_comm]
  have hcard4 : Set.ncard ({u0, u1, f i, f (i + 1)} : Set V3) = 4 := by
    rw [hB, show ({elV vl 0, elV vl 1, f i, f (i + 1)} : Set V3) =
      insert (elV vl 0) (insert (elV vl 1) ({f i, f (i + 1)} : Set V3)) from rfl, ← hfiel]
    exact MCELL4_CARD4 V vl hp hs hbarvl hnn
  exact (CARD4_IN_PAIRS u0 u1 (f i) (f (i + 1)) (f j) ((ccUh V [u0, u1, f j]).getD 3 0)
    hcard4 (by rw [hB, hseteq, hsett])).symm

theorem K4_CC_WI_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 0, elV ul 1, f i] = 4) :
    ccCell V [elV ul 0, elV ul 1, f i] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
  have hfpre := cw_f_suc_pre hn (LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr) i
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 0) (elV ul 1) w0 n f i hp hs hr hn rfl hnc with
    hgoal | hB
  · exact hgoal
  · exfalso
    have hlL : leaf V [elV ul 0, elV ul 1, f i] :=
      s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr)
    obtain ⟨e0, e1, -⟩ := cw_el_uh hp hs hlL
    have hcc := cw_ccCell_eq_mcell4 hk
    have hchi1 : 0 < chiMsb [elV ul 0, elV ul 1, f (i + (n - 1))] (f i) := by
      have h := LEAF_RANK4_CHI_MSB_ALT V (ccUh V [elV ul 0, elV ul 1, f i]) w0 n f
        (i + (n - 1)) hp hs (cw_bar_uh hp hs hlL) (by rw [e0, e1]; exact hr)
        (by rw [e0, e1]; exact hnc) hn (hcc ▸ CC_CELL_NOT_NULLSET hp hs hlL)
        (by rw [e0, e1, hfpre, ← hcc]; exact hB)
      rwa [e0, e1, hfpre] at h
    have hchi2 := K4_CHI_MSB_POS (V := V) (ul := [elV ul 0, elV ul 1, f i]) hp hs hlL hk
    have hm := CC_CELL_WEDGE_MATCH_UH V ul (elV ul 0) (elV ul 1) w0 n f (i + (n - 1)) i hp hs hr
      hnc hn rfl (hfpre.symm ▸ hB) hk
    have hmem : f (i + (n - 1)) ∈ ({f i, (ccUh V [elV ul 0, elV ul 1, f i]).getD 3 0} : Set V3) :=
      by
      rw [hm, hfpre]; exact Set.mem_insert _ _
    rcases hmem with hA' | hB'
    · exact cw_f_ne_shift hp hs hr hnc hn (by omega) (by omega) i hA'
    · have hswap := chi_msb_swap_23 (elV ul 0) (elV ul 1) (f i) (f (i + (n - 1)))
      rw [← Set.mem_singleton_iff.mp hB'] at hchi2; linarith

theorem K4_CC_WIM (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 1, elV ul 0, f i] = 4) :
    ccCell V [elV ul 1, elV ul 0, f i] ⊆
      wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) := by
  have hpair : ({elV ul 1, elV ul 0} : Set V3) = {elV ul 0, elV ul 1} := Set.pair_comm _ _
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 1) (elV ul 0) w0 n f i hp hs hr hn hpair hnc with
    hA | hgoal
  · exfalso
    have hlLb : leaf V [elV ul 1, elV ul 0, f i] :=
      (ZASUVOR hp hs (s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr))).1
    obtain ⟨g0, g1, g2⟩ := cw_el_uh hp hs hlLb
    have hbuh := cw_bar_uh hp hs hlLb
    have hcc := cw_ccCell_eq_mcell4 hk
    have hnnuh : ¬ nullSet (mcell4 V (ccUh V [elV ul 1, elV ul 0, f i])) :=
      hcc ▸ CC_CELL_NOT_NULLSET hp hs hlLb
    have hsetuh := BARV3_SET_OF_LIST4 V _ hp hbuh
    have hcard' : Set.ncard ((ccUh V [elV ul 1, elV ul 0, f i]).toFinset : Set V3) = 4 := by
      rw [hsetuh]
      exact CC_CELL_EXTREME_CARD (pp := (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0) hp hs hlLb
        (by rw [ite_eq_right (by omega : ccKe V [elV ul 1, elV ul 0, f i] ≠ 3)])
    set vl := [elV ul 0, elV ul 1, f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0]
    have hsE : ((ccUh V [elV ul 1, elV ul 0, f i]).toFinset : Set V3) = (vl.toFinset : Set V3) := by
      rw [hsetuh, g0, g1, g2]; ext q; simp [vl]; tauto
    obtain ⟨hrep1, hrep2⟩ := MCELL4_REPARAM V _ vl hp hs hcard' hsE rfl hnnuh hbuh
    have hchi1 : 0 < chiMsb [elV ul 0, elV ul 1, f i] (f (i + 1)) :=
      LEAF_RANK4_CHI_MSB_ALT V vl w0 n f i hp hs hrep2 hr hnc hn (hrep1 ▸ hnnuh)
        (hrep1 ▸ hcc ▸ hA)
    have hchi2 := K4_CHI_MSB_POS (V := V) (ul := [elV ul 1, elV ul 0, f i]) hp hs hlLb hk
    have hm := CC_CELL_WEDGE_MATCH_UH V ul (elV ul 1) (elV ul 0) w0 n f i i hp hs hr hnc hn
      hpair hA hk
    have hmem : (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0 ∈ ({f i, f (i + 1)} : Set V3) := by
      rw [← hm]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    rcases hmem with hu | hu
    · have hmem2 : f (i + 1) ∈ ({f i, (ccUh V [elV ul 1, elV ul 0, f i]).getD 3 0} : Set V3) := by
        rw [hm]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      rcases hmem2 with h2' | h2'
      · exact cw_f_ne_shift hp hs hr hnc hn (by omega) hn i h2'
      · exact cw_f_ne_shift hp hs hr hnc hn (by omega) hn i ((Set.mem_singleton_iff.mp h2').trans
        hu)
    · have hswap := chi_msb_swap_01 (elV ul 1) (elV ul 0) (f i) (f (i + 1))
      rw [Set.mem_singleton_iff.mp hu] at hchi2; linarith
  · exact hgoal

theorem K3_CC_WI_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 0, elV ul 1, f i] = 3) :
    ccCell V [elV ul 0, elV ul 1, f i] ⊆ wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1)) := by
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 0) (elV ul 1) w0 n f i hp hs hr hn rfl hnc with
    hgoal | hB
  · exact hgoal
  · exfalso
    have hmem := LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr
    rw [S_LEAF_SET, Set.mem_ofPred_eq] at hmem
    rcases hmem.2 with hd | hd
    · exact absurd (hk.symm.trans hd) (by decide)
    · have hfpre := cw_f_suc_pre hn (LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr) i
      exact WEDGE_UNIQUE_CC_CELL V ul w0 n f (i + (n - 1)) i hp hs hr hn hnc
        ⟨hfpre.symm ▸ hB, hfpre.symm ▸ K4_CC_WIM V ul w0 n f i hp hs hr hnc hn hd⟩

theorem K3_CC_WIM_ALT (V : Set V3) (ul : List V3) (w0 : V3) (n : ℕ) (f : ℕ → V3)
    (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0) (hn : 1 < n)
    (hk : ccKe V [elV ul 1, elV ul 0, f i] = 3) :
    ccCell V [elV ul 1, elV ul 0, f i] ⊆
      wedgeGe (elV ul 0) (elV ul 1) (f (i + (n - 1))) (f i) := by
  rcases CC_CELL_SUBSET_WEDGE V ul (elV ul 1) (elV ul 0) w0 n f i hp hs hr hn
      (Set.pair_comm _ _) hnc with hA | hgoal
  · exfalso
    have hmem := LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f i hr
    rw [S_LEAF_SET, Set.mem_ofPred_eq] at hmem
    rcases hmem.2 with hd | hd
    · exact WEDGE_UNIQUE_CC_CELL V ul w0 n f i i hp hs hr hn hnc
        ⟨K4_CC_WI_ALT V ul w0 n f i hp hs hr hnc hn hd, hA⟩
    · exact absurd (hk.symm.trans hd) (by decide)
  · exact hgoal

theorem NO_4CELL_IMP_K3 (V : Set V3) (W : Set V3) (ul : List V3) (w0 : V3) (n : ℕ)
    (f : ℕ → V3) (i : ℕ) (hp : Packing V) (hs : saturated V)
    (hr : leaf_rank V [elV ul 0, elV ul 1] w0 n f)
    (hnc : ¬ Collinear3 (elV ul 0) (elV ul 1) w0)
    (hW : W = wedgeGe (elV ul 0) (elV ul 1) (f i) (f (i + 1))) (hn : 1 < n)
    (hno4 : ¬ ∃ vl, barV V 3 vl ∧ {elV ul 0, elV ul 1} ∈ edgeX V (mcell4 V vl) ∧
      mcell4 V vl ⊆ W) :
    ccKe V [elV ul 1, elV ul 0, f (i + 1)] = 3 ∧
      ccKe V [elV ul 0, elV ul 1, f i] = 3 ∧
      ccCell V [elV ul 0, elV ul 1, f i] ⊆ W ∧
      ccCell V [elV ul 1, elV ul 0, f (i + 1)] ⊆ W ∧
      ccCell V [elV ul 0, elV ul 1, f i] ≠ ccCell V [elV ul 1, elV ul 0, f (i + 1)] := by
  have hleafA : ∀ j, leaf V [elV ul 0, elV ul 1, f j] :=
    fun j => (LEAF_RANK_S_LEAF V [elV ul 0, elV ul 1] w0 n f j hr).1
  have hleafB : ∀ j, leaf V [elV ul 1, elV ul 0, f j] := fun j => (ZASUVOR hp hs (hleafA j)).1
  have hper := LEAF_RANK_PERIODIC V [elV ul 0, elV ul 1] w0 n f hr
  have hfpre : f ((i + 1) + (n - 1)) = f i := by
    rw [show (i + 1) + (n - 1) = i + n - 1 + 1 by omega]; exact F_SUC_PRE (by omega) hper i
  have hkey : ∀ (a b c : V3), leaf V [a, b, c] → ccKe V [a, b, c] = 4 →
      ({a, b} : Set V3) = {elV ul 0, elV ul 1} → ccCell V [a, b, c] ⊆ W → False := by
    intro a b c hlf hk4 hpair hsub
    have hcc := cw_ccCell_eq_mcell4 hk4
    obtain ⟨g0, g1, -⟩ := cw_el_uh hp hs hlf
    have hst := STEM_EDGEX hp hs hlf
    change ({elV (ccUh V [a, b, c]) 0, elV (ccUh V [a, b, c]) 1} : Set V3) ∈ _ at hst
    rw [hcc, g0, g1, hpair] at hst
    exact hno4 ⟨ccUh V [a, b, c], cw_bar_uh hp hs hlf, hst, hcc ▸ hsub⟩
  have hkB : ccKe V [elV ul 1, elV ul 0, f (i + 1)] = 3 :=
    (CC_KE_34 V _).resolve_right fun hk =>
      hkey _ _ _ (hleafB (i + 1)) hk (Set.pair_comm _ _)
        (hW.symm ▸ hfpre ▸ K4_CC_WIM V ul w0 n f (i + 1) hp hs hr hnc hn hk)
  have hkA : ccKe V [elV ul 0, elV ul 1, f i] = 3 :=
    (CC_KE_34 V _).resolve_right fun hk =>
      hkey _ _ _ (hleafA i) hk rfl (hW.symm ▸ K4_CC_WI_ALT V ul w0 n f i hp hs hr hnc hn hk)
  refine ⟨hkB, hkA, hW.symm ▸ K3_CC_WI_ALT V ul w0 n f i hp hs hr hnc hn hkA,
    hW.symm ▸ hfpre ▸ K3_CC_WIM_ALT V ul w0 n f (i + 1) hp hs hr hnc hn hkB, fun heq => ?_⟩
  obtain ⟨gA0, gA1, -⟩ := cw_el_uh hp hs (hleafA i)
  obtain ⟨gB0, gB1, -⟩ := cw_el_uh hp hs (hleafB (i + 1))
  have h01 := (List.cons.inj (FUEIMOV_3 hs hp (hleafA i) (hleafB (i + 1)) hkA
    (by change ({elV _ 0, elV _ 1} : Set V3) = {elV _ 0, elV _ 1}
        rw [gA0, gA1, gB0, gB1, Set.pair_comm]) heq)).1
  exact hnc (collinear3_of_eq h01.symm)

/-- HOL `JSPEVYT`: a non-collinear triangle with `hl ≤ 1.34`, `dist u0 u1 ≥ 2*hminus`, and `dist u0
u2 ≥ 2` satisfies `dist u1 u2 < 2*hminus`. -/
theorem JSPEVYT_EXPLICIT (u0 u1 u2 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hnc : ¬ Collinear3 u0 u1 u2) (hhl : hl [u0, u1, u2] ≤ 1.34)
    (h1 : 2 * hminus ≤ dist u0 u1) (h2 : 2 ≤ dist u0 u2) :
    dist u1 u2 < 2 * hminus := by
  have haff : ¬ affineDependent ({u0, u1, u2} : Set V3) :=
    p25_not_affdep3 (ne₁₂_of_not_collinear hnc) (ne₁₃_of_not_collinear hnc)
      (ne₂₃_of_not_collinear hnc) hnc
  have hset : ([u0, u1, u2].toFinset : Set V3) = ({u0, u1, u2} : Set V3) := by ext x; simp
  have heta : eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) ≤ 1.34 := by
    rw [← RADV_ETAY u0 u1 u2 hnc, ← hset]; exact hhl
  have hsqrt8 : (2.68 : ℝ) ≤ Real.sqrt 8 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.68)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hupper : ∀ a b : V3, a ∈ ({u0, u1, u2} : Set V3) → b ∈ ({u0, u1, u2} : Set V3) →
      dist a b ≤ Real.sqrt 8 := fun a b ha hb => by
    have h := RADV_MONO ({u0, u1, u2} : Set V3) ({a, b} : Set V3) haff
      (by intro z hz; rcases hz with rfl | rfl <;> assumption) (Set.insert_nonempty a {b}).ne_empty
    rw [RADV2, RADV_ETAY u0 u1 u2 hnc] at h; linarith
  by_contra hcon; push Not at hcon
  have hbank := proj_bank_JSPEVYT hnl 1 1 1 (dist u0 u1) (dist u1 u2) (dist u0 u2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 (hupper u0 u1 (by simp) (by simp)) hcon (hupper u1 u2 (by simp) (by simp))
    h2 (hupper u0 u2 (by simp) (by simp))
  rw [(mi_eta_y_sym (dist u0 u1) (dist u1 u2) (dist u0 u2)).2] at hbank
  have hnn : 0 ≤ eta_y (dist u0 u1) (dist u0 u2) (dist u1 u2) := Real.sqrt_nonneg _
  nlinarith

theorem CELL_CLUSTER_ESTIMATE_REDUCE (V : Set V3) (_hp : Packing V) (_hs : saturated V)
    (hedge : ∀ u0 u1 : V3, u0 ≠ u1 → hminus ≤ hl [u0, u1] → hl [u0, u1] ≤ hplus →
      0 ≤ setSum {X | {u0, u1} ∈ edgeX V X ∧ X ∈ mcellSet V} fun X =>
        gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X) :
    cellClusterInequality V := by
  intro e
  change 0 ≤ setSum {X : Set V3 | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V}
    (fun X => gammaX V X lmfun * criticalWeight V X + betaBumpV1 V e X)
  by_cases hempty : {X : Set V3 | e ∈ criticalEdgeX V X ∧ X ∈ mcellSet V} = ∅
  · rw [hempty]; simp [setSum]
  · obtain ⟨X0, ⟨u, v, rfl, ⟨a, b, heqab, -, -, hab⟩, hlo, hhi⟩, -⟩ :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have huv : u ≠ v := by
      rintro rfl
      rcases Set.pair_eq_pair_iff.mp heqab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (h1.symm.trans h2)
      · exact hab (h2.symm.trans h1)
    have hset : {X : Set V3 | {u, v} ∈ criticalEdgeX V X ∧ X ∈ mcellSet V} =
        {X : Set V3 | {u, v} ∈ edgeX V X ∧ X ∈ mcellSet V} := by
      ext X
      exact ⟨fun ⟨⟨_, _, _, he, _, _⟩, hm⟩ => ⟨he, hm⟩,
             fun ⟨he, hm⟩ => ⟨⟨u, v, rfl, he, hlo, hhi⟩, hm⟩⟩
    rw [hset]; exact hedge u v huv hlo hhi

theorem cc_card_data (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_card_v11 (cc_data_v8 V f u0 u1) = Set.ncard (s_leaf V [u0, u1]) :=
  rfl

theorem cc_real_data (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_azim_v11 (cc_data_v8 V f u0 u1) = azim_mcell V f u0 u1 ∧
      cc_gg_v11 (cc_data_v8 V f u0 u1) = gg_mcell V f u0 u1 ∧
        cc_gg3a_v11 (cc_data_v8 V f u0 u1) =
            (fun i => gammaX V (ccCell V [u0, u1, f i]) lmfun *
              criticalWeight V (ccCell V [u0, u1, f i])) ∧
          cc_gg3b_v11 (cc_data_v8 V f u0 u1) =
            (fun i => gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
              criticalWeight V (ccCell V [u1, u0, f (i + 1)])) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cc_bool_data (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_subcrit_v11 (cc_data_v8 V f u0 u1) =
        (fun i => dist (f i) (f (i + 1)) < 2 * hminus) ∧
      cc_crit_v11 (cc_data_v8 V f u0 u1) =
        (fun i => 2 * hminus ≤ dist (f i) (f (i + 1)) ∧
          dist (f i) (f (i + 1)) ≤ 2 * hplus) ∧
      cc_supercrit_v11 (cc_data_v8 V f u0 u1) =
        (fun i => 2 * hplus < dist (f i) (f (i + 1))) ∧
      cc_small_v11 (cc_data_v8 V f u0 u1) =
        (fun i => dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
      cc_small_eta_v11 (cc_data_v8 V f u0 u1) =
        (fun i => hl [u0, u1, f i] < 1.34) ∧
      cc_4cell_v11 (cc_data_v8 V f u0 u1) =
        (fun i => ∃ ul, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul) ∧
          mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cc_bool_model_data (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (u0 u1 : V3)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hsize : HasSizeP25 (s_leaf V [u0, u1]) n)
    (h0 : u0 ∈ V) (h1 : u1 ∈ V) (_hnc : ¬ Collinear3 u0 u1 w0)
    (hcey : criticalEdgeY (dist u0 u1)) (hr : leaf_rank V [u0, u1] w0 n f) :
    cc_bool_model_v11 (cc_data_v8 V f u0 u1) := by
  obtain ⟨hsub, hcrit, hsuper, hsmall, heta, h4c⟩ := cc_bool_data V f u0 u1
  have hcard : cc_card_v11 (cc_data_v8 V f u0 u1) = n := hsize.2
  have hper : ∀ i, f (i + n) = f i := hr.2.1
  have hstep : ∀ i, f (i + n + 1) = f (i + 1) := fun i => by
    rw [show i + n + 1 = (i + 1) + n by omega, hper]
  have hmhp : 2 * hminus ≤ 2 * hplus := by
    have : hminus < (1.26 : ℝ) := mi_hminus_lt_h0; change 2 * hminus ≤ 2 * 1.3254; linarith
  refine ⟨by rw [hcard]; omega,
    fun i => by rw [hsub, hcard]; dsimp only; rw [hper, hstep],
    fun i => by rw [hcrit, hcard]; dsimp only; rw [hper, hstep],
    fun i => by rw [hsuper, hcard]; dsimp only; rw [hper, hstep],
    fun i => by rw [hsmall, hcard]; dsimp only; rw [hper],
    fun i => by rw [heta, hcard]; dsimp only; rw [hper],
    fun i => by rw [h4c, hcard]; dsimp only; rw [hper, hstep],
    fun i => by rw [hcrit, hsuper]; rintro ⟨⟨-, hle⟩, hgt⟩; linarith,
    fun i => by rw [hcrit, hsub]; rintro ⟨⟨hge, -⟩, hlt⟩; linarith,
    fun i => by rw [hsuper, hsub]; rintro ⟨hgt, hlt⟩; linarith,
    fun i _ => by
      rw [hsub, hcrit, hsuper]
      rcases lt_or_ge (dist (f i) (f (i + 1))) (2 * hminus) with hlt | hge
      · exact Or.inr (Or.inl hlt)
      · rcases le_or_gt (dist (f i) (f (i + 1))) (2 * hplus) with hle | hgt
        · exact Or.inl ⟨hge, hle⟩
        · exact Or.inr (Or.inr hgt),
    fun i hse => ?_⟩
  rw [heta] at hse; rw [hsmall]
  have hnci := LEAF_RANK_COLLINEAR V [u0, u1] w0 n f i hp hs hr
  have hfiV := S_LEAF_SUBSET_PACKING V [u0, u1] hp hs (LEAF_RANK_S_LEAF V [u0, u1] w0 n f i hr)
  have hd0i : 2 ≤ dist u0 (f i) := hp.dist_ge_two h0 hfiV (ne₁₃_of_not_collinear hnci)
  have hd1i : 2 ≤ dist u1 (f i) := hp.dist_ge_two h1 hfiV (ne₂₃_of_not_collinear hnci)
  rcases le_total (dist u0 (f i)) (dist u1 (f i)) with hle | hge
  · have hfar := JSPEVYT_EXPLICIT u0 u1 (f i) hnl hnci hse.le hcey.1 hd0i
    exact ⟨lt_of_le_of_lt hle hfar, hfar⟩
  · have hnci' : ¬ Collinear3 u1 u0 (f i) := fun h => hnci (by
      change Collinear ℝ ({u0, u1, f i} : Set V3)
      rwa [show ({u0, u1, f i} : Set V3) = {u1, u0, f i} by ext z; simp; tauto])
    have hhl' : hl [u1, u0, f i] ≤ 1.34 := by
      have hset : ([u1, u0, f i].toFinset : Set V3) = ([u0, u1, f i].toFinset : Set V3) := by
        ext x; simp; tauto
      change radV ([u1, u0, f i].toFinset : Set V3) ≤ 1.34
      rw [hset]
      exact hse.le
    have hfar := JSPEVYT_EXPLICIT u1 u0 (f i) hnl hnci' hhl' (dist_comm u0 u1 ▸ hcey.1) hd1i
    exact ⟨hfar, lt_of_le_of_lt hge hfar⟩

theorem cc_prep_model_data (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (u0 u1 : V3)
    (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hnc : ¬ Collinear3 u0 u1 w0) (hr : leaf_rank V [u0, u1] w0 n f) :
    cc_bool_prep_v11 (cc_data_v8 V f u0 u1) := by
  intro i hqy hnext
  rw [cc_qy_v11] at hqy hnext
  have hper := LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr
  have hleaf : leaf V [u0, u1, f (i + 1)] :=
    s_leaf_leaf V _ _ (LEAF_RANK_S_LEAF V [u0, u1] w0 n f (i + 1) hr)
  rcases CC_KE_34 V [u0, u1, f (i + 1)] with hk3 | hk4
  · have hmem' : f (i + 1) ∈ s_leaf V [u1, u0] :=
      S_LEAF_SYM V u0 u1 hp hs ▸ LEAF_RANK_S_LEAF V [u0, u1] w0 n f (i + 1) hr
    rw [S_LEAF_SET, Set.mem_ofPred_eq] at hmem'
    have hk4b : ccKe V [u1, u0, f (i + 1)] = 4 :=
      hmem'.2.resolve_right fun h4 => absurd (hk3.symm.trans h4) (by decide)
    have hcc' := cw_ccCell_eq_mcell4 hk4b
    have hfpre : f ((i + 1) + (n - 1)) = f i := by
      rw [show (i + 1) + (n - 1) = i + n - 1 + 1 by omega]; exact F_SUC_PRE (by omega) hper i
    have hsub' := hfpre ▸ hcc' ▸ K4_CC_WIM V [u0, u1] w0 n f (i + 1) hp hs hr hnc hn hk4b
    have hleaf' : leaf V [u1, u0, f (i + 1)] := hmem'.1
    have hstem' := STEM_EDGEX hp hs hleaf'
    obtain ⟨g0, g1, -⟩ := cw_el_uh hp hs hleaf'
    change ({elV _ 0, elV _ 1} : Set V3) ∈ _ at hstem'
    rw [hcc', g0, g1, Set.pair_comm] at hstem'
    exact hqy ⟨ccUh V [u1, u0, f (i + 1)], cw_bar_uh hp hs hleaf', hstem', hsub'⟩
  · have hcc := cw_ccCell_eq_mcell4 hk4
    have hstem := STEM_EDGEX hp hs hleaf
    obtain ⟨g0, g1, -⟩ := cw_el_uh hp hs hleaf
    change ({elV _ 0, elV _ 1} : Set V3) ∈ _ at hstem
    rw [hcc, g0, g1] at hstem
    exact hnext ⟨ccUh V [u0, u1, f (i + 1)], cw_bar_uh hp hs hleaf, hstem,
      hcc ▸ K4_CC_WI_ALT V [u0, u1] w0 n f (i + 1) hp hs hr hnc hn hk4⟩

theorem LEAF_DOMAIN (V : Set V3) (ul : List V3) (hs : saturated V) (hp : Packing V)
    (hl' : leaf V ul) :
    ¬ Collinear3 (elV ul 0) (elV ul 1) (elV ul 2) ∧
      2 ≤ dist (elV ul 1) (elV ul 2) ∧ 2 ≤ dist (elV ul 0) (elV ul 2) ∧
      2 ≤ dist (elV ul 0) (elV ul 1) ∧
      dist (elV ul 1) (elV ul 2) < 2 * Real.sqrt 2 ∧
      dist (elV ul 0) (elV ul 2) < 2 * Real.sqrt 2 ∧
      dist (elV ul 0) (elV ul 1) < 2 * Real.sqrt 2 ∧
      eta_y (dist (elV ul 0) (elV ul 1)) (dist (elV ul 0) (elV ul 2))
          (dist (elV ul 1) (elV ul 2)) < Real.sqrt 2 := by
  rcases ul with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · exact absurd hl'.1.1 (by simp)
  · exact absurd hl'.1.1 (by simp)
  · exact absurd hl'.1.1 (by simp)
  · simp only [elV, List.getD_cons_zero, List.getD_cons_succ]
    have hnc : ¬ Collinear3 a b c := fun hcol => GBEWYFX hp hs hl' (by simpa using hcol)
    have hset : ([a, b, c].toFinset : Set V3) = ({a, b, c} : Set V3) := by ext q; simp
    have hrad : radV ({a, b, c} : Set V3) < Real.sqrt 2 := by
      have h2 := hl'.2; rwa [hl, hset] at h2
    have hab := ne₁₂_of_not_collinear hnc
    have hac := ne₁₃_of_not_collinear hnc
    have hbc := ne₂₃_of_not_collinear hnc
    have haff : ¬ affineDependent ({a, b, c} : Set V3) := p25_not_affdep3 hab hac hbc hnc
    have hdist : ∀ p q : V3, p ∈ ({a, b, c} : Set V3) → q ∈ ({a, b, c} : Set V3) →
        dist p q < 2 * Real.sqrt 2 := fun p q hp' hq' => by
      have dp := (OAPVION2_concl ({a, b, c} : Set V3) haff p hp').symm
      have dq := (OAPVION2_concl ({a, b, c} : Set V3) haff q hq').symm
      rw [dist_comm] at dp
      linarith [dist_triangle p (circumcenter ({a, b, c} : Set V3)) q]
    have hmemV : ∀ p ∈ ({a, b, c} : Set V3), p ∈ V := fun p hp' =>
      BARV_SUBSET V 2 [a, b, c] hl'.1 (hset.symm ▸ hp')
    exact ⟨hnc,
      hp.dist_ge_two (hmemV b (by simp)) (hmemV c (by simp)) hbc,
      hp.dist_ge_two (hmemV a (by simp)) (hmemV c (by simp)) hac,
      hp.dist_ge_two (hmemV a (by simp)) (hmemV b (by simp)) hab,
      hdist b c (by simp) (by simp), hdist a c (by simp) (by simp), hdist a b (by simp) (by simp),
      by rw [← RADV_ETAY a b c hnc]; exact hrad⟩
  · exact absurd hl'.1.1 (by simp)

theorem CELL_CLUSTER_N_LE_1 (V : Set V3) (u0 u1 : V3) (hnl : pack_nonlinear_non_ox3q1h)
    (hp : Packing V) (hs : saturated V) (hlo : hminus ≤ hl [u0, u1])
    (hhi : hl [u0, u1] ≤ hplus) (hcard : Set.ncard (s_leaf V [u0, u1]) ≤ 1) :
    0 ≤ setSum {X | {u0, u1} ∈ edgeX V X ∧ X ∈ mcellSet V} fun X =>
      gammaX V X lmfun * criticalWeight V X + betaBumpV1 V {u0, u1} X := by
  have hnn_of_edge : ∀ {X}, {u0, u1} ∈ edgeX V X → ¬ nullSet X := fun ⟨_, _, _, ha, _, _⟩ hnull =>
    by rw [VX, ite_eq_left hnull] at ha; exact ha
  by_cases h4 : ∃ ul : List V3, barV V 3 ul ∧ {u0, u1} ∈ edgeX V (mcell4 V ul)
  · obtain ⟨ul, hb, he4⟩ := h4
    obtain ⟨vl, hbvl, hu0, hu1, heq4⟩ := MCELL4_EDGE_FIRST hs hp hb he4
    have h2 := S_LEAF_CARD2 V vl hp hs hbvl (heq4 ▸ hnn_of_edge he4)
    have : elV vl 0 = u0 ∧ elV vl 1 = u1 := ⟨hu0.symm, hu1.symm⟩
    rw [this.1, this.2] at h2; omega
  · unfold setSum; split_ifs with hfin
    · refine Finset.sum_nonneg fun X hXm => ?_
      obtain ⟨hXedge, i, ul, hXeq, hb⟩ := hfin.mem_toFinset.mp hXm
      have hnnX := hnn_of_edge hXedge
      have hi4 : i ≤ 4 := by
        by_contra hgt; push Not at hgt
        refine h4 ⟨ul, hb, ?_⟩
        have hm4 : mcell i V ul = mcell4 V ul := by
          simp only [mcell, ite_eq_right (by omega : i ≠ 0), ite_eq_right (by omega : i ≠ 1),
            ite_eq_right (by omega : i ≠ 2), ite_eq_right (by omega : i ≠ 3)]
        rwa [hXeq, hm4] at hXedge
      have hcrit : ({u0, u1} : Set V3) ∈ criticalEdgeX V X := ⟨u0, u1, rfl, hXedge, hlo, hhi⟩
      interval_cases i
      · exfalso; have h := BumpP4.EDGE_IMP_K2 V ul 0 hs hp hb (by omega); rw [hXeq, h] at hXedge;
        exact hXedge
      · exfalso; have h := BumpP4.EDGE_IMP_K2 V ul 1 hs hp hb (by omega); rw [hXeq, h] at hXedge;
        exact hXedge
      · exact GAMMAX_NO_BETA V ul X {u0, u1} 2 hp hs hb hXeq hnnX (by omega) hcrit
          (TSKAJXY_2 V X ul hnl hs hp hb hXeq)
      · exact GAMMAX_NO_BETA V ul X {u0, u1} 3 hp hs hb hXeq hnnX (by omega) hcrit
          (TSKAJXY_3 V X ul hnl hs hp hb hXeq hnnX)
      · exfalso; rw [hXeq] at hXedge; exact h4 ⟨ul, hb, hXedge⟩
    · exact le_refl _

theorem NOT_COPLANAR_AFF_3 (s : Set V3) (hnc : ¬ Coplanar s) : affDim s = 3 := by
  by_contra hne
  have hsne : s ≠ ∅ := fun he => hnc (he ▸ coplanar_empty)
  have hcast : ((Module.finrank ℝ (vectorSpan ℝ s) : ℕ) : ℤ) ≠ 3 := by
    rwa [affDim_ne_empty hsne] at hne
  have hle : Module.finrank ℝ (vectorSpan ℝ s) ≤ 3 := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (vectorSpan ℝ s)
  obtain ⟨v1, v2, hspan⟩ : ∃ v1 v2 : V3,
      (vectorSpan ℝ s : Submodule ℝ V3) ≤ Submodule.span ℝ ({v1, v2} : Set V3) := by
    by_cases h2 : Module.finrank ℝ (vectorSpan ℝ s) = 2
    · have hb := Module.finBasisOfFinrankEq ℝ (vectorSpan ℝ s) h2
      refine ⟨hb 0, hb 1, fun w hw => ?_⟩
      have hwspan : (⟨w, hw⟩ : ↥(vectorSpan ℝ s)) ∈
          Submodule.span ℝ ({hb 0, hb 1} : Set ↥(vectorSpan ℝ s)) :=
        Submodule.span_mono (fun y hy => by obtain ⟨i, rfl⟩ := hy; fin_cases i <;> simp)
          (hb.span_eq.symm ▸ Submodule.mem_top)
      obtain ⟨r, t, hrt⟩ := Submodule.mem_span_pair.mp hwspan
      exact Submodule.mem_span_pair.mpr ⟨r, t, congrArg Subtype.val hrt⟩
    · obtain ⟨v, hv⟩ := (finrank_le_one_iff (K := ℝ) (V := ↥(vectorSpan ℝ s))).mp (by omega)
      refine ⟨v, 0, fun w hw => ?_⟩
      obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
      refine Submodule.mem_span_pair.mpr ⟨c, 0, ?_⟩
      rw [zero_smul, add_zero]
      exact congrArg Subtype.val hc
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hsne
  refine hnc ⟨p, p + v1, p + v2, fun q hq => ?_⟩
  have hqp : q -ᵥ p ∈ vectorSpan ℝ s :=
    direction_affineSpan ℝ s ▸ AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ s hq) (subset_affineSpan ℝ s hp)
  have hdir : Submodule.span ℝ ({v1, v2} : Set V3) ≤
      (affineSpan ℝ ({p, p + v1, p + v2} : Set V3)).direction := by
    rw [direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ (show p ∈ ({p, p + v1, p + v2} : Set V3) by simp)]
    refine Submodule.span_mono fun z hz => ?_
    rcases Set.mem_insert_iff.mp hz with h | h
    · rw [h]; exact ⟨p + v1, by simp, by simp⟩
    · rw [Set.mem_singleton_iff.mp h]; exact ⟨p + v2, by simp, by simp⟩
  rw [show (q : V3) = (q -ᵥ p) +ᵥ p from (vsub_vadd ..).symm]
  exact AffineSubspace.vadd_mem_of_mem_direction (hdir (hspan hqp)) (mem_affineSpan ℝ (by simp))

theorem LEAF_RANK_LEAF (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hr : leaf_rank V [u0, u1] w0 n f) : leaf V [u0, u1, f i] :=
  (LEAF_RANK_S_LEAF V [u0, u1] w0 n f i hr).1

end Kepler.Text
end

/-! ### Section: `WedgePrep` -/
section
/-!
# Wedge Geometry and Periodic Cell-Cluster Preparation (`Kepler.Text.Packing.Ox3q1h.WedgePrep`)

Establishes Voronoi 4-simplex circumradius and dihedral bounds along leaf wedges
(`RAD_PI_IMP_WEDGE4`, `EDGE_LE_2RAD`, `WEDGE3_Y4`), characterizes the 4-cell case
(`cc_4_cc_ke4`, `cc_4_cc_cell`), and packages the real periodic cell-cluster
parameters (`real_periodic_data`).
-/

namespace Kepler.Text

open Kepler.Geom Set MeasureTheory
open scoped Pointwise

private theorem p25rpi_azim0_of_affGe {v0 v1 w z : V3} (hw : ¬ Collinear3 v0 v1 w)
    (hv0v1 : v0 ≠ v1) (hw0 : w ≠ v0) (hw1 : w ≠ v1) (t1 t2 t3 : ℝ) (ht3 : 0 ≤ t3)
    (hsum : t1 + t2 + t3 = 1) (hz : z = t1 • v0 + t2 • v1 + t3 • w) :
    azim v0 v1 w z = 0 := by
  by_cases hcolz : Collinear3 v0 v1 z
  · simp [azim, hcolz]
  · have ht3pos : 0 < t3 := lt_of_le_of_ne ht3 fun ht3z => hcolz <|
      (collinear3_iff_smul (Ne.symm hv0v1)).mpr ⟨t2, by
        rw [hz, ← ht3z, zero_smul, add_zero, show t1 = 1 - t2 by linarith]; module⟩
    refine (azim_eq_zero_iff_alt hw hcolz).mpr <| (affGt_pair_iff hv0v1 hw0 hw1).mpr
      ⟨t3, ht3pos, t2, ?_⟩
    rw [hz, show t1 = 1 - t2 - t3 by linarith]; module

private theorem p25rpi_affGe22_coeffs {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (hz : z ∈ affGe ({a, b} : Set V3) ({x, y} : Set V3)) :
    ∃ aa bb xx yy : ℝ, 0 ≤ xx ∧ 0 ≤ yy ∧ aa + bb + xx + yy = 1 ∧
      z = aa • a + bb • b + xx • x + yy • y := by
  obtain ⟨f, hfin, hval, hpos, hone⟩ := hz
  have hT : hfin.toFinset = ({a, b, x, y} : Finset V3) := by ext w; simp; tauto
  rw [hT, Finset.sum_insert (by simp [hax, hay, hab]), Finset.sum_insert (by simp [hbx, hby]),
    Finset.sum_insert (by simp [hxy]), Finset.sum_singleton] at hval hone
  exact ⟨f a, f b, f x, f y, hpos x (by simp), hpos y (by simp), by linarith, by rw [hval]; abel⟩

private theorem p25rpi_mem_affGt22 {a b x y z : V3}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x) (hby : b ≠ y)
    (aa bb xx yy : ℝ) (hxx : 0 < xx) (hyy : 0 < yy) (hsum : aa + bb + xx + yy = 1)
    (hz : z = aa • a + bb • b + xx • x + yy • y) :
    z ∈ affGt ({a, b} : Set V3) ({x, y} : Set V3) := by
  have hfin : (({a, b} : Set V3) ∪ ({x, y} : Set V3)).Finite := by simp
  have hT : hfin.toFinset = ({a, b, x, y} : Finset V3) := by ext w; simp; tauto
  refine ⟨fun w => if w = x then xx else if w = y then yy else if w = b then bb else aa,
    hfin, ?_, ?_, ?_⟩
  · rw [hT, hz, Finset.sum_insert (by simp [hax, hay, hab]), Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp [hax, hay, hab, hbx, hby, hxy.symm]; abel
  · rintro w (rfl | rfl)
    · simpa using hxx
    · simpa [hxy.symm] using hyy
  · rw [hT, Finset.sum_insert (by simp [hax, hay, hab]), Finset.sum_insert (by simp [hbx, hby]),
      Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    simp [hax, hay, hab, hbx, hby, hxy.symm]; linarith

private theorem p25rpi_affGe22_subset_wedgeGe (u0 u1 w1 w2 : V3)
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
    p25rpi_affGe22_coeffs hu0u1 hw1w2 hw1v0.symm hw2v0.symm hw1v1.symm hw2v1.symm hz
  change 0 ≤ azim u0 u1 w1 z ∧ azim u0 u1 w1 z ≤ azim u0 u1 w1 w2
  by_cases hyyz : yy = 0
  · rw [p25rpi_azim0_of_affGe hw1 hu0u1 hw1v0 hw1v1 aa bb xx hxx0 (by linarith)
      (by simpa [hyyz] using hzy)]
    exact ⟨le_rfl, azim_nonneg u0 u1 w1 w2⟩
  · have hyypos : 0 < yy := lt_of_le_of_ne hyy0 (Ne.symm hyyz)
    by_cases hxxz : xx = 0
    · have hzy2 : z - u0 = yy • (w2 - u0) + bb • (u1 - u0) := by
        rw [hzy, hxxz, show aa = 1 - bb - yy by linarith]; module
      have hzGt : z ∈ affGt ({u0, u1} : Set V3) ({w2} : Set V3) :=
        (affGt_pair_iff hu0u1 hw2v0 hw2v1).mpr ⟨yy, hyypos, bb, hzy2⟩
      have hncz : ¬ Collinear3 u0 u1 z := fun hcol => by
        obtain ⟨t, ht⟩ := (collinear3_iff_smul (Ne.symm hu0u1)).mp hcol
        rw [hzy2] at ht
        have hstep : yy • (w2 - u0) = yy • (((t - bb) / yy) • (u1 - u0)) := by
          rw [smul_smul, mul_div_cancel₀ _ hyypos.ne', sub_smul]
          linear_combination (norm := module) ht
        exact hw2 ((collinear3_iff_smul (Ne.symm hu0u1)).mpr
          ⟨(t - bb) / yy, smul_right_injective _ hyypos.ne' hstep⟩)
      exact ⟨azim_nonneg u0 u1 w1 z, ((azim_eq_azim_iff_alt hw1 hncz hw2).mpr hzGt).le⟩
    · have hzGt := p25rpi_mem_affGt22 hu0u1 hw1w2 hw1v0.symm hw2v0.symm hw1v1.symm hw2v1.symm
        aa bb xx yy (lt_of_le_of_ne hxx0 (Ne.symm hxxz)) hyypos hone hzy
      have hzW : z ∈ Kepler.Geom.wedge u0 u1 w1 w2 := by
        rw [wedge_eq_affGt hw1 hw2 hpos hpi]; exact hzGt
      exact WEDGE_SUBSET_WEDGE_GE u0 u1 w1 w2 hzW

private theorem p25rpi_coplanar_combo {u0 u1 w1 w2 : V3}
    (hw1 : ¬ Collinear3 u0 u1 w1) (hcop : Coplanar ({u0, u1, w1, w2} : Set V3)) :
    ∃ β γ : ℝ, w2 - u0 = β • (u1 - u0) + γ • (w1 - u0) := by
  obtain ⟨p, q, r, hsp⟩ := hcop
  set T : Set V3 := {u0, u1, w1}; set U : Set V3 := {u0, u1, w1, w2}
  have hsub2 : ∀ a b c : V3, vectorSpan ℝ ({a, b, c} : Set V3) ≤ Submodule.span ℝ ({b - a, c - a} :
    Set V3) := by
    intro a b c
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ ({a, b, c} : Set V3) by simp),
      Submodule.span_le]
    rintro _ ⟨y, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hdUle : vectorSpan ℝ U ≤ Submodule.span ℝ ({q - p, r - p} : Set V3) := by
    have h1 : vectorSpan ℝ U ≤ vectorSpan ℝ ({p, q, r} : Set V3) := by
      simpa only [direction_affineSpan] using AffineSubspace.direction_le (affineSpan_le.mpr hsp)
    exact h1.trans (hsub2 p q r)
  have hTsubU : T ⊆ U := fun _ hx => by
    simp only [T, U, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  have hdT : Module.finrank ℝ (vectorSpan ℝ T) = 2 := by
    have hdim := NOT_COLLINEAR_AFF_DIM2 u0 u1 w1 hw1
    have hne : T ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨u0, Set.mem_insert _ _⟩
    rw [affDim_ne_empty hne] at hdim
    exact_mod_cast hdim
  have hpair : Module.finrank ℝ (Submodule.span ℝ ({q - p, r - p} : Set V3)) ≤ 2 := by
    have h2 := finrank_span_finset_le_card (R := ℝ) ({q - p, r - p} : Finset V3)
    unfold Set.finrank at h2
    rw [Finset.coe_insert, Finset.coe_singleton] at h2
    exact h2.trans ((Finset.card_insert_le _ _).trans (by simp))
  have hdU2 : Module.finrank ℝ (vectorSpan ℝ U) = 2 := by
    have := Submodule.finrank_mono (vectorSpan_mono (k := ℝ) hTsubU)
    have := Submodule.finrank_mono hdUle; omega
  have hTeq : vectorSpan ℝ T = Submodule.span ℝ ({u1 - u0, w1 - u0} : Set V3) := by
    refine le_antisymm (hsub2 u0 u1 w1) (Submodule.span_le.mpr ?_)
    rintro _ (rfl | rfl) <;> exact vsub_mem_vectorSpan ℝ (by simp [T]) (by simp [T])
  have hspEq : Submodule.span ℝ ({u1 - u0, w1 - u0} : Set V3) = vectorSpan ℝ U :=
    Submodule.eq_of_le_of_finrank_eq
      (hTeq ▸ vectorSpan_mono (k := ℝ) hTsubU) (by rw [← hTeq, hdT, hdU2])
  have hm4 : (w2 - u0 : V3) ∈ Submodule.span ℝ ({u1 - u0, w1 - u0} : Set V3) :=
    hspEq ▸ vsub_mem_vectorSpan ℝ (by simp [U]) (by simp [U])
  obtain ⟨β, γ, hcombo⟩ := Submodule.mem_span_pair.mp hm4
  exact ⟨β, γ, hcombo.symm⟩

private theorem p25rpi_azim_0_or_pi_of_combo {u0 u1 w1 w2 : V3}
    (hw1 : ¬ Collinear3 u0 u1 w1) (hw2 : ¬ Collinear3 u0 u1 w2) (hu0u1 : u0 ≠ u1)
    (hcombo : ∃ β γ : ℝ, w2 - u0 = β • (u1 - u0) + γ • (w1 - u0)) :
    azim u0 u1 w1 w2 = 0 ∨ azim u0 u1 w1 w2 = Real.pi := by
  obtain ⟨β, γ, hβγ⟩ := hcombo
  obtain ⟨f1, f2, f3, hon, halign⟩ := exists_on3_eq_smul (u1 - u0) (sub_ne_zero.mpr hu0u1.symm)
  have hax : (u1 - u0 : V3) = dist u1 u0 • f3 := by rwa [dist_eq_norm]
  obtain ⟨psi, r1, r2, -, hr2, hz1, hz2⟩ := azim_frame_spec hw1 hw2 hon hax hu0u1.symm
  have hzline : zOf f1 f2 (w2 - u0) = (γ : ℂ) * ((r1 : ℂ) * Complex.exp ((psi : ℂ) * Complex.I)) :=
    by
    rw [hβγ, zOf_add, zOf_smul, zOf_smul, zOf_axis hax hon, hz1]; ring
  rw [exp_add_I] at hz2
  have hkey : (r2 : ℂ) * Complex.exp ((azim u0 u1 w1 w2 : ℂ) * Complex.I) = (γ : ℂ) * (r1 : ℂ) :=
    mul_left_cancel₀ (Complex.exp_ne_zero ((psi : ℂ) * Complex.I))
      (by linear_combination (norm := ring_nf) (hz2.symm.trans hzline))
  have hsin : Real.sin (azim u0 u1 w1 w2) = 0 := by
    have him := congrArg Complex.im hkey
    rcases (by simpa using him : r2 = 0 ∨ Real.sin (azim u0 u1 w1 w2) = 0) with h | h
    · exact absurd h hr2.ne'
    · exact h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have h0 : 0 ≤ (n : ℝ) * Real.pi := hn ▸ azim_nonneg u0 u1 w1 w2
  have h2 : (n : ℝ) * Real.pi < 2 * Real.pi := hn ▸ azim_lt_two_pi u0 u1 w1 w2
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast (mul_nonneg_iff_left_nonneg_of_pos Real.pi_pos).mp h0
  have hn2 : n < 2 := by exact_mod_cast (mul_lt_mul_iff_left₀ Real.pi_pos).mp h2
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> simp [← hn]

theorem p25rpi_vor4_affDim0 (V : Set V3) (hp : Packing V) (u0 u1 w1 w2 : V3)
    (hSV : ({u0, u1, w1, w2} : Set V3) ⊆ V)
    (hncop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3))
    (hrad : radV ({u0, u1, w1, w2} : Set V3) < Real.sqrt 2) :
    voronoiSet V ({u0, u1, w1, w2} : Set V3)
        = {circumcenter ({u0, u1, w1, w2} : Set V3)} ∧
      affDim (voronoiSet V ({u0, u1, w1, w2} : Set V3)) = 0 := by
  set S : Set V3 := {u0, u1, w1, w2}
  have hu0S : u0 ∈ S := by simp [S]
  have hfin : S.Finite := by simp [S]
  have haff3 : affDim S = 3 := NOT_COPLANAR_AFF_3 S hncop
  have hind : ¬ affineDependent S := by
    refine p6_affdep_of_dim S hfin ?_
    have h4 : Nat.card S ≤ 4 := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_insert_le _ _).trans <| Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans <| Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) 1) 1
    omega
  have hcc := CIRCUMCENTER_IN_VORONOI_SET V S hp hSV hind hrad
  have hmem : ∀ x ∈ voronoiSet V S, ∀ u ∈ S, ∀ v ∈ V, dist x u ≤ dist x v :=
    fun x hx u hu v hv => (Set.mem_sInter.mp hx) (voronoiClosed V u) ⟨u, hu, rfl⟩ v hv
  have hdist0 : ∀ x ∈ voronoiSet V S, ∀ u ∈ S, dist x u = dist x u0 := fun x hx u hu =>
    le_antisymm (hmem x hx u hu u0 (hSV hu0S)) (hmem x hx u0 hu0S u (hSV hu))
  have hcceq : ∀ u ∈ S, dist (circumcenter S) u = radV S := fun u hu =>
    (OAPVION2_concl S hind u hu).symm
  have htop : vectorSpan ℝ S = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    have hdim : ((Module.finrank ℝ (vectorSpan ℝ S) : ℕ) : ℤ) = 3 := by
      rw [← haff3, affDim_of_nonempty ⟨u0, by simp [S]⟩]
    rw [finrank_euclideanSpace_fin]; exact_mod_cast hdim
  have hperp : ∀ z : V3, (∀ u ∈ S, ∀ u' ∈ S, inner ℝ z (u' - u) = 0) → z = 0 := fun z hz => by
    have hzker : ∀ d ∈ vectorSpan ℝ S, inner ℝ z d = 0 := fun d hd => by
      rw [vectorSpan_def] at hd
      refine Submodule.span_induction (p := fun e _ => inner ℝ z e = 0) ?_ (by simp)
        (fun _ _ _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
        (fun _ _ _ hx => by rw [inner_smul_right, hx, mul_zero]) hd
      rintro _ ⟨u, hu, u', hu', rfl⟩; exact hz u' hu' u hu
    exact inner_self_eq_zero.mp (hzker z (htop ▸ Submodule.mem_top))
  have huniq : ∀ x ∈ voronoiSet V S, x = circumcenter S := fun x hx => by
    refine (sub_eq_zero.mp <| hperp (circumcenter S - x) fun u hu u' hu' => ?_).symm
    have hdiff : ∀ p : V3, ‖p - u'‖ = ‖p - u‖ → inner ℝ p u - inner ℝ p u' = (‖u‖ ^ 2 - ‖u'‖ ^ 2) /
      2 :=
      fun p hpN => by
        have h1 := norm_sub_sq_real p u; have h2 := norm_sub_sq_real p u'
        rw [congrArg (· ^ 2) hpN] at h2; linear_combination (norm := ring_nf) (-(1 / 2)) *
          h1.symm.trans h2
    have hXE := hdiff x (by rw [← dist_eq_norm, ← dist_eq_norm, hdist0 x hx u' hu', hdist0 x hx u
      hu])
    have hCE := hdiff (circumcenter S) (by rw [← dist_eq_norm, ← dist_eq_norm, hcceq u' hu', hcceq u
      hu])
    rw [inner_sub_right, inner_sub_left, inner_sub_left]; linear_combination (norm := ring_nf) (hXE
      - hCE)
  have hsing : voronoiSet V S = {circumcenter S} :=
    Set.ext fun q => ⟨huniq q, fun hq => hq ▸ hcc⟩
  exact ⟨hsing, hsing ▸ affDim_singleton (circumcenter S)⟩

theorem p25rpi_init_len {xl zl : List V3} (h : initialSublist xl zl) :
    xl.length ≤ zl.length := by obtain ⟨t, ht⟩ := h; rw [ht, List.length_append]; omega

private theorem p25rpi_init_unique {xl yl zl : List V3} {n : ℕ}
    (h1 : initialSublist xl zl) (h2 : initialSublist yl zl)
    (hl1 : xl.length = n) (hl2 : yl.length = n) : xl = yl := by
  obtain ⟨t1, ht1⟩ := h1; obtain ⟨t2, ht2⟩ := h2
  rcases List.append_eq_append_iff.1 (ht1.symm.trans ht2) with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩ <;>
    (simp only [List.length_append] at hl1 hl2; simp [show t = [] from List.length_eq_zero_iff.1 (by
      omega)])

theorem p25rpi_init_self {vl ul : List V3} (h : initialSublist vl ul)
    (hlen : vl.length = ul.length) : vl = ul :=
  p25rpi_init_unique h ⟨[], by simp⟩ hlen rfl

theorem p25rpi_init_shift {vl : List V3} {a b c d : V3}
    (h : initialSublist vl [a, b, c, d]) (h3 : vl.length ≤ 3) :
    initialSublist vl [a, b, c] := by
  obtain ⟨t, ht⟩ := h; set k := vl.length
  refine ⟨[a, b, c].drop k, ?_⟩
  have hv : vl = [a, b, c].take k := by
    have : vl = [a, b, c, d].take k := by rw [ht, List.take_left]
    rw [this, show ([a, b, c] : List V3) = [a, b, c, d].take 3 from rfl, List.take_take,
      Nat.min_eq_left h3]
  rw [hv, List.take_append_drop]

private theorem p25rpi_barV3_of_ncop (V : Set V3) (hp : Packing V) (u0 u1 w1 w2 : V3)
    (hleaf1 : leaf V [u0, u1, w1]) (hw2V : w2 ∈ V)
    (hncop : ¬ Coplanar ({u0, u1, w1, w2} : Set V3))
    (hrad : radV ({u0, u1, w1, w2} : Set V3) < Real.sqrt 2) :
    barV V 3 [u0, u1, w1, w2] := by
  have hV3 : ([u0, u1, w1].toFinset : Set V3) ⊆ V := (hleaf1.1.2 _ ⟨⟨[], rfl⟩, by simp⟩).2.1
  have hset : ([u0, u1, w1, w2].toFinset : Set V3) = ({u0, u1, w1, w2} : Set V3) := by ext x; simp
  have hSV : ([u0, u1, w1, w2].toFinset : Set V3) ⊆ V := by
    intro x hx; rw [hset] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> first | exact hw2V | exact hV3 (by simp)
  refine ⟨rfl, fun vl ⟨hinit, hpos⟩ => ?_⟩
  rcases Nat.lt_or_ge vl.length 4 with h4 | h4
  · exact hleaf1.1.2 vl ⟨p25rpi_init_shift hinit (by omega), hpos⟩
  · have heq : vl = [u0, u1, w1, w2] := by
      apply p25rpi_init_self hinit
      have hh := p25rpi_init_len hinit
      change vl.length ≤ 4 at hh
      change vl.length = 4
      omega
    subst heq
    refine ⟨by simp, hSV, ?_⟩
    have h0 := (p25rpi_vor4_affDim0 V hp u0 u1 w1 w2 (hset ▸ hSV) hncop hrad).2
    rw [voronoiList, hset]; simp [h0]

theorem RAD_PI_IMP_WEDGE4 (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (i : ℕ)
    (u0 u1 : V3) (hn : 1 < n) (hp : Packing V) (hs : saturated V)
    (hnc : ¬ Collinear3 u0 u1 w0) (hr : leaf_rank V [u0, u1] w0 n f)
    (hapi : azim u0 u1 (f i) (f (i + 1)) < Real.pi)
    (hrad : radV {u0, u1, f i, f (i + 1)} < Real.sqrt 2) :
    ∃ ul, mcell4 V ul ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧ barV V 3 ul ∧
      {u0, u1} ∈ edgeX V (mcell4 V ul) := by
  have hli := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hlip := LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr
  have hcolA := (LEAF_DOMAIN V [u0, u1, f i] hs hp hli).1
  have hcolB := (LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hlip).1
  have hu0u1 : u0 ≠ u1 := fun he => hnc (collinear3_of_eq he.symm)
  have hA := LEAF_RANK_AZIM_NZ V [u0, u1] w0 n f i hs hp hr hn hnc
  simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at hcolA hcolB hA
  have hposA : 0 < azim u0 u1 (f i) (f (i + 1)) := lt_of_le_of_ne (azim_nonneg _ _ _ _) (Ne.symm hA)
  have hncop : ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) := fun hcop => by
    rcases p25rpi_azim_0_or_pi_of_combo hcolA hcolB hu0u1 (p25rpi_coplanar_combo hcolA hcop) with h0
      | hπ
    · exact hA h0
    · linarith
  have hw2V : f (i + 1) ∈ V := (hlip.1.2 [u0, u1, f (i + 1)] ⟨⟨[], rfl⟩, by simp⟩).2.1 (by simp)
  have hbar := p25rpi_barV3_of_ncop V hp u0 u1 (f i) (f (i + 1)) hli hw2V hncop hrad
  have hset4 : ([u0, u1, f i, f (i + 1)].toFinset : Set V3) = ({u0, u1, f i, f (i + 1)} : Set V3) :=
    by ext; simp
  have hlt : hl [u0, u1, f i, f (i + 1)] < Real.sqrt 2 := by rwa [hl, hset4]
  have hnn : ¬ nullSet (mcell4 V [u0, u1, f i, f (i + 1)]) := fun h0 => by
    simp only [mcell4, hlt, ↓reduceIte, hset4] at h0
    exact absurd h0 (ZWVCBMN u0 u1 (f i) (f (i + 1)) hncop).ne'
  refine ⟨[u0, u1, f i, f (i + 1)], ?_, hbar, ?_⟩
  · rw [MCELL4_CONVEX_HULL V _ hp hs hbar hnn]
    simpa [elV] using (CONVEX_HULL_4_SUBSET_AFF_GE_2_2 u0 u1 (f i) (f (i + 1))).trans
      (p25rpi_affGe22_subset_wedgeGe u0 u1 (f i) (f (i + 1)) hcolA hcolB hposA hapi)
  · rw [BumpP4.MCELL4_EDGE V _ u0 u1 hp hs hnn hbar]
    exact ⟨hu0u1, by rintro x (rfl | rfl) <;> simp⟩

theorem LEAF_RANK_SUC_INJ (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) : f i ≠ f (i + 1) := by
  let _ := hp; let _ := hs; let _ := hnc
  intro heq
  have hper := LEAF_RANK_PERIODIC V [u0, u1] w0 n f hr
  have h1 : f i = f (i % n) := (p25_f_mod hper i).symm
  have h2 : f (i + 1) = f ((i + 1) % n) := (p25_f_mod hper (i + 1)).symm
  have h3 := Nat.mod_lt i (by omega : 0 < n); have h4 := Nat.mod_lt (i + 1) (by omega : 0 < n)
  rcases lt_trichotomy (i % n) ((i + 1) % n) with hlt | heq' | hgt
  · have := hr.2.2 _ _ h3 h4 hlt; rw [← h2, ← h1, heq] at this; linarith
  · exact absurd heq' (MOD_INJ1_ALT_p25 (by omega) (by omega) (by omega) i)
  · have := hr.2.2 _ _ h4 h3 hgt; rw [← h1, ← h2, heq] at this; linarith

theorem DIST_I_SUCI (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n) (hp : Packing V)
    (hs : saturated V) (hnc : ¬ Collinear3 u0 u1 w0) (hr : leaf_rank V [u0, u1] w0 n f) :
    2 ≤ dist (f i) (f (i + 1)) := by
  let _ := hnl
  have hmem : ∀ k : ℕ, f k ∈ V := fun k =>
    ((LEAF_RANK_LEAF V u0 u1 w0 n f k hr).1.2 [u0, u1, f k] ⟨⟨[], rfl⟩, by simp⟩).2.1 (by simp)
  exact hp.dist_ge_two (hmem i) (hmem (i + 1)) (LEAF_RANK_SUC_INJ V u0 u1 w0 n f i hp hs hr hnc hn)

theorem p25w_atn2_eq_arctan {A B : ℝ} (hA : 0 < A) :
    atn2 A B = Real.arctan (B / A) := by
  unfold atn2
  split_ifs with hb hb2 hb3
  · rfl
  · rw [show A / B = (B / A)⁻¹ by field_simp, Real.arctan_inv_of_pos (div_pos hb2 hA)]; ring
  · rw [show A / B = (B / A)⁻¹ by field_simp, Real.arctan_inv_of_neg (div_neg_of_neg_of_pos hb3
    hA)]; ring
  · have hB : B = 0 := le_antisymm (not_lt.mp hb2) (not_lt.mp hb3)
    linarith [show A ≤ |B| from not_lt.mp hb, show |B| = 0 by simp [hB]]

private theorem p25w_ratio_le {x1 x2 x3 x4 x4' x5 x6 : ℝ} (hx1 : 0 < x1)
    (h44 : x4 ≤ x4') (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (hd' : 0 < deltaX x1 x2 x3 x4' x5 x6) :
    -(deltaX4 x1 x2 x3 x4 x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6)
      ≤ -(deltaX4 x1 x2 x3 x4' x5 x6) / Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) := by
  set d0 := deltaX4 x1 x2 x3 x4 x5 x6; set d1 := deltaX4 x1 x2 x3 x4' x5 x6
  set D0 := deltaX x1 x2 x3 x4 x5 x6; set D1 := deltaX x1 x2 x3 x4' x5 x6
  have hsub : d1 = d0 - 2 * x1 * (x4' - x4) := by simp only [d0, d1, deltaX4]; ring
  have hmid : 2 * (D1 - D0) = (d0 + d1) * (x4' - x4) := by
    simp only [d0, d1, D0, D1, deltaX, deltaX4]
    ring
  have hinv : d0 ^ 2 + 4 * x1 * D0 = d1 ^ 2 + 4 * x1 * D1 := by
    simp only [d0, d1, D0, D1, deltaX, deltaX4]
    ring
  have hdec : d1 ≤ d0 := by nlinarith only [hsub, hx1, h44]
  have hs0lt : 0 < 4 * x1 * D0 := by positivity
  have hs1lt : 0 < 4 * x1 * D1 := by positivity
  rcases le_or_gt 0 d1 with hP1 | hP1
  · have hDle : D0 ≤ D1 := by nlinarith only [hmid, hP1, hdec, h44]
    have hsq : Real.sqrt (4 * x1 * D0) ≤ Real.sqrt (4 * x1 * D1) := Real.sqrt_le_sqrt (by nlinarith
      only [hx1, hDle])
    refine le_trans (div_le_div_of_nonneg_right (by linarith only [hdec]) (Real.sqrt_nonneg _))
      ((div_le_div_iff₀ (Real.sqrt_pos.mpr hs0lt) (Real.sqrt_pos.mpr hs1lt)).mpr
        (mul_le_mul_of_nonpos_left hsq (by linarith only [hP1])))
  · rcases le_or_gt 0 d0 with hP0 | hP0
    · exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith only [hP0]) (Real.sqrt_nonneg _))
        (div_nonneg (by linarith only [hP1]) (Real.sqrt_nonneg _))
    · have hDle : D1 ≤ D0 := by nlinarith only [hmid, hP0, hP1, h44]
      have hsqnum : d0 ^ 2 * (4 * x1 * D1) ≤ d1 ^ 2 * (4 * x1 * D0) := by
        have hcert : (D1 - D0) * (d1 ^ 2 + 4 * x1 * D1) * (4 * x1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by
            positivity)) (by positivity)
        linear_combination (4 * x1 * D1) * hinv + hcert
      have hA2 : (-d0 / Real.sqrt (4 * x1 * D0)) ^ 2 ≤ (-d1 / Real.sqrt (4 * x1 * D1)) ^ 2 := by
        rw [div_pow, div_pow, neg_sq, neg_sq, Real.sq_sqrt hs0lt.le, Real.sq_sqrt hs1lt.le,
          div_le_div_iff₀ hs0lt hs1lt]
        exact hsqnum
      exact (abs_le_of_sq_le_sq' hA2 (div_pos (by linarith) (Real.sqrt_pos.mpr hs1lt)).le).2

private theorem p25w_dihXf_mono_x4 {x1 x2 x3 x4 x4' x5 x6 : ℝ} (hx1 : 0 < x1)
    (h44 : x4 ≤ x4') (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (_hd' : 0 ≤ deltaX x1 x2 x3 x4' x5 x6) :
    dihXf x1 x2 x3 x4 x5 x6 ≤ dihXf x1 x2 x3 x4' x5 x6 := by
  have hs0 : 0 < 4 * x1 * deltaX x1 x2 x3 x4 x5 x6 := by positivity
  unfold dihXf
  rcases lt_or_ge 0 (deltaX x1 x2 x3 x4' x5 x6) with hD1 | hD1
  · rw [p25w_atn2_eq_arctan (Real.sqrt_pos.mpr hs0), p25w_atn2_eq_arctan (Real.sqrt_pos.mpr (by
    positivity))]
    linarith [Real.arctan_le_arctan_iff.mpr (p25w_ratio_le hx1 h44 hd hD1)]
  · have hP1le : deltaX4 x1 x2 x3 x4' x5 x6 ≤ 0 := by
      have hsub : deltaX4 x1 x2 x3 x4' x5 x6 = deltaX4 x1 x2 x3 x4 x5 x6 - 2 * x1 * (x4' - x4) := by
        simp only [deltaX4]; ring
      have hmid : 2 * (deltaX x1 x2 x3 x4' x5 x6 - deltaX x1 x2 x3 x4 x5 x6) =
          (deltaX4 x1 x2 x3 x4 x5 x6 + deltaX4 x1 x2 x3 x4' x5 x6) * (x4' - x4) := by
        simp only [deltaX, deltaX4]; ring
      by_contra hcon; nlinarith only [hcon, hsub, hmid, hd, hD1, h44, mul_nonneg (mul_nonneg
        zero_le_two hx1.le) (sub_nonneg.mpr h44)]
    have hz : Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4' x5 x6) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by nlinarith only [hx1, hD1])
    rw [hz, p25w_atn2_eq_arctan (Real.sqrt_pos.mpr hs0)]
    have hArcL := (Real.arctan_lt_pi_div_two (-(deltaX4 x1 x2 x3 x4 x5 x6) /
      Real.sqrt (4 * x1 * deltaX x1 x2 x3 x4 x5 x6))).le
    unfold atn2; split_ifs with hb1 hb2 hb3
    · linarith [abs_nonneg (-(deltaX4 x1 x2 x3 x4' x5 x6))]
    · simp only [zero_div, Real.arctan_zero]; linarith
    · linarith
    · linarith [Real.pi_pos]

private theorem p25w_dihY_mono_y4 {y1 y2 y3 y4 y4' y5 y6 : ℝ} (hy1 : 0 < y1)
    (hy4 : 0 ≤ y4) (h44 : y4 ≤ y4') (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hd' : 0 ≤ deltaY y1 y2 y3 y4' y5 y6) :
    dihY y1 y2 y3 y4 y5 y6 ≤ dihY y1 y2 y3 y4' y5 y6 :=
  p25w_dihXf_mono_x4 (mul_pos hy1 hy1) (by nlinarith) hd hd'

theorem EDGE_LE_2RAD {x1 x2 x3 x4 x5 x6 : ℝ} (hd : 0 < deltaX x1 x2 x3 x4 x5 x6)
    (h4 : 0 < x4) (h5 : 0 < x5) (h6 : 0 < x6) (hup : 0 < upsX x4 x5 x6) :
    x4 ≤ 4 * rad2XP25 x1 x2 x3 x4 x5 x6 := by
  let _ := h5; let _ := h6
  have hchi0 : (x4 * x5 * x6) * (4 * deltaX x1 x2 x3 x4 x5 x6) ≤ upsX x4 x5 x6 * rhoX x1 x2 x3 x4 x5
    x6 := by
    have hid : rhoX x1 x2 x3 x4 x5 x6 * upsX x4 x5 x6 =
        (-x1*x4*x4 + x1*x4*x5 + x2*x4*x5 - x2*x5*x5 + x1*x4*x6 + x3*x4*x6 +
          x2*x5*x6 + x3*x5*x6 - 2*x4*x5*x6 - x3*x6*x6) ^ 2 +
        4 * deltaX x1 x2 x3 x4 x5 x6 * (x4 * x5 * x6) := by simp only [rhoX, deltaX, upsX]; ring
    have hsq := sq_nonneg (-x1*x4*x4 + x1*x4*x5 + x2*x4*x5 - x2*x5*x5 + x1*x4*x6 + x3*x4*x6 +
      x2*x5*x6 + x3*x5*x6 - 2*x4*x5*x6 - x3*x6*x6)
    linarith only [hid, hsq]
  have hface : upsX x4 x5 x6 ≤ 4 * x5 * x6 := by
    have huf : 4 * x5 * x6 - upsX x4 x5 x6 = (x5 + x6 - x4) ^ 2 := by simp only [upsX]; ring
    linarith only [huf, sq_nonneg (x5 + x6 - x4)]
  have hchord : x4 ≤ 4 * (x4 * x5 * x6 / upsX x4 x5 x6) := by
    rw [← mul_div_assoc, le_div_iff₀ hup]; nlinarith only [h4, hface]
  have heta : x4 * x5 * x6 / upsX x4 x5 x6 ≤ rad2XP25 x1 x2 x3 x4 x5 x6 := by
    simp only [rad2XP25, rad2X]; rw [div_le_div_iff₀ hup (by positivity)]; linarith only [hchi0]
  linarith only [hchord, heta]

theorem RAD2_Y_SQRT8 {y1 y2 y3 y5 y6 : ℝ} (h5 : 2 ≤ y5) (h6 : 2 ≤ y6)
    (h5' : y5 < 4) (h6' : y6 < 4) (hd : 0 < deltaY y1 y2 y3 (Real.sqrt 8) y5 y6) :
    2 ≤ rad2YP25 y1 y2 y3 (Real.sqrt 8) y5 y6 := by
  have hs8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  rw [deltaY, hs8] at hd; rw [rad2YP25, hs8]
  linarith [EDGE_LE_2RAD hd (by norm_num) (by positivity) (by positivity) (UPS_X8_POS h5 h5' h6
    h6')]

theorem WEDGE3_Y4 (V : Set V3) (f : ℕ → V3) (w0 : V3) (n : ℕ) (i : ℕ) (u0 u1 : V3)
    (y1 y2 y3 y5 y6 : ℝ) (hnl : pack_nonlinear_non_ox3q1h) (hn : 1 < n)
    (hp : Packing V) (hs : saturated V) (hnc : ¬ Collinear3 u0 u1 w0)
    (hr : leaf_rank V [u0, u1] w0 n f) (hcey : criticalEdgeY (dist u0 u1))
    (hno4 : ¬ ∃ vl, barV V 3 vl ∧ {u0, u1} ∈ edgeX V (mcell4 V vl) ∧
      mcell4 V vl ⊆ wedgeGe u0 u1 (f i) (f (i + 1)))
    (hy1 : y1 = dist u0 u1) (hy2 : y2 = dist u0 (f i))
    (hy3 : y3 = dist u0 (f (i + 1))) (hy5 : y5 = dist u1 (f (i + 1)))
    (hy6 : y6 = dist u1 (f i)) :
    ∃ y4, 2 ≤ y4 ∧ y4 ≤ 2 * Real.sqrt 2 ∧ 0 < deltaY y1 y2 y3 y4 y5 y6 ∧
      dihY y1 y2 y3 y4 y5 y6 ≤ azim u0 u1 (f i) (f (i + 1)) ∧
      2 ≤ rad2YP25 y1 y2 y3 y4 y5 y6 ∧
      (azim u0 u1 (f i) (f (i + 1)) < Real.pi →
        dist (f i) (f (i + 1)) ≤ 2 * Real.sqrt 2 → y4 = dist (f i) (f (i + 1))) := by
  subst hy1 hy2 hy3 hy5 hy6
  have hleafA := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hleafB := LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr
  obtain ⟨hcolA, h2_6, h2_2, h2_1, lt6, lt2, -, -⟩ := LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA
  obtain ⟨hcolB, h2_5, h2_3, -, lt5, lt3, -, -⟩ := LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB
  simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at hcolA h2_6 h2_2 h2_1 lt6 lt2
  simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at hcolB h2_5 h2_3 lt5 lt3
  have hdsuc := DIST_I_SUCI V u0 u1 w0 n f i hnl hn hp hs hnc hr
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; norm_num
  have h28 : (2 : ℝ) ≤ Real.sqrt 8 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsq2lt4 : (2 : ℝ) * Real.sqrt 2 < 4 := by
    have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hd8 : ∀ z : ℝ, 2 ≤ z → z ≤ Real.sqrt 8 →
      0 < deltaY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) z
        (dist u1 (f (i + 1))) (dist u1 (f i)) := fun z hz hz' =>
    proj_bank_FWGKMBZ hnl _ _ _ _ _ _ hcey.1 hcey.2 h2_2 (hs8 ▸ lt2.le) h2_3 (hs8 ▸ lt3.le)
      hz hz' h2_5 (hs8 ▸ lt5.le) h2_6 (hs8 ▸ lt6.le)
  have hrad8 := RAD2_Y_SQRT8 h2_5 h2_6 (by linarith) (by linarith) (hd8 _ h28 le_rfl)
  have hdih8lt := DIH_Y_LT_PI (by linarith) (hd8 _ h28 le_rfl)
  rcases le_or_gt Real.pi (azim u0 u1 (f i) (f (i + 1))) with hapi | hlt
  · exact ⟨Real.sqrt 8, h28, hs8.le, hd8 _ h28 le_rfl, hdih8lt.le.trans hapi, hrad8,
      fun hcon _ => absurd hcon (not_lt.mpr hapi)⟩
  · have hdih_le : dihY (dist u0 u1) (dist u0 (f i)) (dist u0 (f (i + 1))) (dist (f i) (f (i + 1)))
        (dist u1 (f (i + 1))) (dist u1 (f i)) ≤ azim u0 u1 (f i) (f (i + 1)) := by
      rw [← DIHV_EQ_DIH_Y_4PT_B u0 u1 (f i) (f (i + 1)) hcolA hcolB]
      exact DIHV_LE_AZIM u0 u1 (f i) (f (i + 1)) hcolA hcolB
    rcases le_or_gt (dist (f i) (f (i + 1))) (2 * Real.sqrt 2) with hle | hbig
    · have hd3 := hd8 _ hdsuc (hs8 ▸ hle)
      have hncop := (coplanar_delta_y u0 u1 (f i) (f (i + 1))).mpr hd3
      have haff : ¬ affineDependent ({u0, u1, f i, f (i + 1)} : Set V3) :=
        fun hdep => hncop (p25g_affdep4_coplanar hdep)
      have hnn : 0 ≤ radV ({u0, u1, f i, f (i + 1)} : Set V3) := by
        rw [OAPVION2_concl _ haff u0 (by simp)]; exact dist_nonneg
      refine ⟨dist (f i) (f (i + 1)), hdsuc, hle, hd3, hdih_le, ?_, fun _ _ => rfl⟩
      by_contra hcon
      have hlt2 : radV ({u0, u1, f i, f (i + 1)} : Set V3) ^ 2 < 2 := by
        rw [GDRQXLGv3 u0 u1 (f i) (f (i + 1)) hncop]
        simpa only [rad2YP25, pow_two] using not_le.mp hcon
      obtain ⟨vl, hsub4, hbar4, hedge4⟩ :=
        RAD_PI_IMP_WEDGE4 V f w0 n i u0 u1 hn hp hs hnc hr hlt ((Real.lt_sqrt hnn).mpr hlt2)
      exact hno4 ⟨vl, hbar4, hedge4, hsub4⟩
    · have hmono := p25w_dihY_mono_y4 (by linarith) (Real.sqrt_nonneg 8) (hs8 ▸ hbig.le)
        (hd8 _ h28 le_rfl) (DELTA_Y_POS_4POINTS_B u0 u1 (f i) (f (i + 1)))
      exact ⟨Real.sqrt 8, h28, hs8.le, hd8 _ h28 le_rfl, hmono.trans hdih_le, hrad8,
        fun _ hle2 => by linarith⟩

theorem cc_4_cc_ke4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hper : periodic f n) (hn : 1 < n)
    (hl' : leaf V [u0, u1, f i]) (h4 : cc_4 V u0 u1 f i) :
    ccKe V [u0, u1, f i] = 4 := by
  obtain ⟨ul, hbarU, hedge, hwedge⟩ := h4
  obtain ⟨vl, hbarV, hv0, hv1, hswap⟩ := MCELL4_EDGE_FIRST hs hp hbarU hedge
  rcases CC_KE_34 V [u0, u1, f i] with h3 | h4k
  · exfalso
    have hj := F_DEMOD hper hn i
    obtain ⟨he0, he1, -⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hl'
    have hstem := STEM_EDGEX (V := V) (ul := [u0, u1, f i]) hp hs hl'
    rw [he0, he1] at hstem
    have hnnV : ¬ nullSet (mcell4 V vl) := fun hc => by
      rw [← hswap, BumpP4.MCELL4] at hc
      have hempt := BumpP4.RIJRIED V ul 4 hc
      rw [BumpP4.MCELL4, hempt] at hedge; exact Set.notMem_empty _ hedge
    have huniq := MCELL4_FULL_WEDGE V (ccCell V [u0, u1, f i]) vl w0 n f (i % n) hp hs
      (by simp only [elV, ← hv0, ← hv1]; exact hr) hbarV
      (by simp only [elV, ← hv0, ← hv1]; exact hnc)
      hn hnnV (CC_CELL_IN_MCELL_SET hs hp hl')
      (by
        simp only [elV, ← hv0, ← hv1, hj.1, hj.2]
        exact K3_CC_WI_ALT V [u0, u1] w0 n f i hp hs hr hnc hn h3)
      (by simp only [elV, ← hv0, ← hv1]; exact hstem)
      (by simp only [elV, ← hv0, ← hv1, hj.1, hj.2, ← hswap]; exact hwedge)
    obtain ⟨hbarUh, -, -⟩ := (Classical.choose_spec (cc_uh_exists V [u0, u1, f i])) hp hs hl'
    have hvol : ¬ nullSet (mcell 4 V vl ∩ mcell 3 V (ccUh V [u0, u1, f i])) := by
      rw [← BumpP4.MCELL4, show mcell 3 V (ccUh V [u0, u1, f i]) = ccCell V [u0, u1, f i] by rw
        [ccCell, h3],
        huniq, Set.inter_self]
      exact hnnV
    obtain ⟨heqij, -⟩ := AJRIPQN V vl (ccUh V [u0, u1, f i]) 4 3 hs hp hbarV hbarUh (by simp) (by
      simp) hvol
    omega
  · exact h4k

theorem cc_4_cc_cell (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hper : periodic f n)
    (hl' : leaf V [u0, u1, f i]) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i) :
    gg_mcell V f u0 u1 i =
      gammaX V (ccCell V [u0, u1, f i]) lmfun * criticalWeight V (ccCell V [u0, u1, f i]) +
        betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) := by
  have hk4 := cc_4_cc_ke4 V u0 u1 w0 n f i hp hs hr hnc hper hn hl' h4
  obtain ⟨hbarUh, -, -⟩ := (Classical.choose_spec (cc_uh_exists V [u0, u1, f i])) hp hs hl'
  obtain ⟨he0, he1, -⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hl'
  have e0 : (ccUh V [u0, u1, f i]).getD 0 0 = u0 := by rw [he0]; rfl
  have e1 : (ccUh V [u0, u1, f i]).getD 1 0 = u1 := by rw [he1]; rfl
  have hmcc : mcell4 V (ccUh V [u0, u1, f i]) = ccCell V [u0, u1, f i] := by
    rw [ccCell, hk4, ← BumpP4.MCELL4]
  have hgg := MCELL4_GG V (ccUh V [u0, u1, f i]) w0 n f i hp hs
    (by simp only [elV, e0, e1]; exact hr) hbarUh (by simp only [elV, e0, e1]; exact hnc) hn rfl
    (hmcc ▸ CC_CELL_NOT_NULLSET hp hs hl')
    (by simp only [hmcc, elV, e0, e1]; exact K4_CC_WI_ALT V [u0, u1] w0 n f i hp hs hr hnc hn hk4)
  simp only [elV, e0, e1, hmcc] at hgg; exact hgg

theorem cc_real_dat_def (V : Set V3) (f : ℕ → V3) (u0 u1 : V3) :
    cc_qx_v11 (cc_data_v8 V f u0 u1) =
        (fun i => cc_4 V u0 u1 f i ∧ ¬ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus)) ∧
      cc_qy_v11 (cc_data_v8 V f u0 u1) = (fun i => ¬ cc_4 V u0 u1 f i) ∧
      cc_qu_v11 (cc_data_v8 V f u0 u1) =
        (fun i => cc_4 V u0 u1 f i ∧ (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus ∧
          dist (f i) (f (i + 1)) < 2 * hminus) ∧
      cc_hassmall_v11 (cc_data_v8 V f u0 u1) =
        (fun i => (dist u0 (f i) < 2 * hminus ∧ dist u1 (f i) < 2 * hminus) ∧
          dist u0 (f (i + 1)) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) := by
  have h4 : cc_4cell_v11 (cc_data_v8 V f u0 u1) = fun i => cc_4 V u0 u1 f i := rfl
  have hsm : cc_small_v11 (cc_data_v8 V f u0 u1) = fun i => dist u0 (f i) < 2 * hminus ∧ dist u1 (f
    i) < 2 * hminus := rfl
  have hsc : cc_subcrit_v11 (cc_data_v8 V f u0 u1) = fun i => dist (f i) (f (i + 1)) < 2 * hminus :=
    rfl
  refine ⟨funext fun i => propext ?_, rfl, funext fun i => propext ?_, rfl⟩ <;>
    (simp only [cc_qx_v11, cc_qu_v11, cc_hassmall_v11, h4, hsm, hsc]; tauto)

theorem real_periodic_data (V : Set V3) (u0 u1 : V3) (f : ℕ → V3) (n : ℕ)
    (hper : periodic f n) :
    periodic (azim_mcell V f u0 u1) n ∧ periodic (gg_mcell V f u0 u1) n ∧
      periodic (fun i => gammaX V (ccCell V [u0, u1, f i]) lmfun) n ∧
      periodic (fun i => gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun) n ∧
      periodic (fun i => gammaX V (ccCell V [u0, u1, f i]) lmfun *
        criticalWeight V (ccCell V [u0, u1, f i])) n ∧
      periodic (fun i => gammaX V (ccCell V [u1, u0, f (i + 1)]) lmfun *
        criticalWeight V (ccCell V [u1, u0, f (i + 1)])) n := by
  have hadd : ∀ i, f (i + n + 1) = f (i + 1) := fun i => by rw [show i + n + 1 = i + 1 + n by omega,
    hper]
  refine ⟨fun i => ?_, fun i => ?_, fun i => by simp [hper i], fun i => by simp [hadd i],
    fun i => by simp [hper i], fun i => by simp [hadd i]⟩
  · unfold azim_mcell; congr 1; ext X; simp [hper i, hadd i]
  · unfold gg_mcell; congr 1; ext X; simp [hper i, hadd i]

theorem cc_4_UL (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i) :
    ccCell V [u0, u1, f i] = mcell4 V [u0, u1, f i, f (i + 1)] := by
  have hl' := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hk4 := cc_4_cc_ke4 V u0 u1 w0 n f i hp hs hr hnc (LEAF_RANK_PERIODIC V _ w0 n f hr) hn hl' h4
  have hmatch := CC_CELL_WEDGE_MATCH_UH V [u0, u1, f i] u0 u1 w0 n f i i hp hs hr hnc hn rfl
    (K4_CC_WI_ALT V [u0, u1] w0 n f i hp hs hr hnc hn hk4) hk4
  rcases Set.pair_eq_pair_iff.mp hmatch with ⟨-, h3d⟩ | ⟨hbad, -⟩
  · obtain ⟨he0, he1, he2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hl'
    rw [ccCell, hk4, ← BumpP4.MCELL4, LIST_OF_CC_UH hs hp hl', he0, he1, he2, h3d]; rfl
  · exact absurd hbad (LEAF_RANK_SUC_INJ V u0 u1 w0 n f i hp hs hr hnc hn)

theorem p25m_vn_contra {V : Set V3} {ul vm : List V3}
    (h1 : voronoiNondg V ul) (h2 : voronoiNondg V vm)
    (hset : (ul.toFinset : Set V3) = (vm.toFinset : Set V3)) (hlen : ul.length = vm.length + 1) :
      False := by
  have e1 := h1.2.2; have e2 := h2.2.2; simp only [voronoiList, hset, hlen] at e1 e2; omega

private theorem p25m_coplanar_hull_null {t : Set V3} (hcop : Coplanar t) :
    MeasureTheory.volume (convexHull ℝ t) = 0 := by
  obtain ⟨u, v, w, hsp⟩ := hcop
  exact measure_mono_null ((convexHull_subset_affineSpan (s := t)).trans
    (affineSpan_le_of_subset_coe hsp))
    (Measure.addHaar_affineSubspace volume _ (p25_affineSpan_three_ne_top u v w))

theorem CC_4_PROPS (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i) :
    ccKe V [u0, u1, f i] = 4 ∧ hl [u0, u1, f i, f (i + 1)] < Real.sqrt 2 ∧
      convexHull ℝ ({u0, u1, f i, f (i + 1)} : Set V3) = ccCell V [u0, u1, f i] ∧
      ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) ∧
      ccCell V [u0, u1, f i] ⊆ wedgeGe u0 u1 (f i) (f (i + 1)) ∧
      ccCell V [u0, u1, f i] = mcell4 V [u0, u1, f i, f (i + 1)] ∧
      ¬ Collinear3 u0 u1 (f i) ∧ ¬ Collinear3 u0 u1 (f (i + 1)) ∧
      leaf V [u0, u1, f i] ∧ leaf V [u0, u1, f (i + 1)] ∧
      ¬ nullSet (ccCell V [u0, u1, f i]) ∧ barV V 3 [u0, u1, f i, f (i + 1)] := by
  have hl' := LEAF_RANK_LEAF V u0 u1 w0 n f i hr
  have hl'B := LEAF_RANK_LEAF V u0 u1 w0 n f (i + 1) hr
  have hk4 := cc_4_cc_ke4 V u0 u1 w0 n f i hp hs hr hnc (LEAF_RANK_PERIODIC V _ w0 n f hr) hn hl' h4
  have hcc4 := cc_4_UL V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hnull := CC_CELL_NOT_NULLSET hp hs hl'
  have hset4 : ([u0, u1, f i, f (i + 1)].toFinset : Set V3) = ({u0, u1, f i, f (i + 1)} : Set V3) :=
    by ext; simp
  have hhl4 : hl [u0, u1, f i, f (i + 1)] < Real.sqrt 2 := by
    by_contra hcon; rw [hcc4, mcell4, ite_eq_right_iff.mpr fun h => absurd h hcon] at hnull; exact
      hnull measure_empty
  have hcvx : convexHull ℝ ({u0, u1, f i, f (i + 1)} : Set V3) = ccCell V [u0, u1, f i] := by
    rw [hcc4, mcell4, ite_eq_left_iff.mpr fun h => absurd hhl4 h, hset4]
  have hncop : ¬ Coplanar ({u0, u1, f i, f (i + 1)} : Set V3) := fun hcop =>
    hnull (hcvx ▸ p25m_coplanar_hull_null hcop)
  have hw := K4_CC_WI_ALT V [u0, u1] w0 n f i hp hs hr hnc hn hk4
  refine ⟨hk4, hhl4, hcvx, hncop, hw, hcc4, (LEAF_DOMAIN V _ hs hp hl').1,
    (LEAF_DOMAIN V _ hs hp hl'B).1, hl', hl'B, hnull, ?_⟩
  obtain ⟨hbarUh, -, -⟩ := (Classical.choose_spec (cc_uh_exists V [u0, u1, f i])) hp hs hl'
  obtain ⟨he0, he1, -⟩ := EL_CC_UH (V := V) (ul := [u0, u1, f i]) hp hs hl'
  have e0 : (ccUh V [u0, u1, f i]).getD 0 0 = u0 := by rw [he0]; rfl
  have e1 : (ccUh V [u0, u1, f i]).getD 1 0 = u1 := by rw [he1]; rfl
  have hmcc : mcell4 V (ccUh V [u0, u1, f i]) = ccCell V [u0, u1, f i] := by rw [ccCell, hk4, ←
    BumpP4.MCELL4]
  have hbar := MCELL4_BARV_FI V (ccUh V [u0, u1, f i]) w0 n f i hp hs
    (by simp only [elV, e0, e1]; exact hr) hbarUh (by simp only [elV, e0, e1]; exact hnc) hn
    (hmcc ▸ hnull) (by simp only [hmcc, elV, e0, e1]; exact hw)
  simp only [elV, e0, e1] at hbar; exact hbar.1

open Classical in
theorem p25w3_betaBumpV1_cc4 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i) :
    betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) =
      if criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
          dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
          dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus then
        bump (dist u0 u1 / 2) - bump (dist (f i) (f (i + 1)) / 2)
      else 0 := by
  obtain ⟨-, -, -, -, -, hcc4, -, -, hleafA, hleafB, hnull, hbar4⟩ :=
    CC_4_PROPS V u0 u1 w0 n f i hp hs hr hnc hn h4
  have hnn : ¬ nullSet (mcell4 V [u0, u1, f i, f (i + 1)]) := hcc4 ▸ hnull
  have hmsC : ccCell V [u0, u1, f i] ∈ mcellSet V := hcc4 ▸ ⟨4, _, BumpP4.MCELL4 V _, hbar4⟩
  have h01 : u0 ≠ u1 := fun he => hnc (collinear3_of_eq he.symm)
  have hne_of_d : ∀ a b : V3, 2 ≤ dist a b → a ≠ b := fun a b hd hc => by
    subst b
    rw [dist_self] at hd
    linarith
  have hne02 := hne_of_d _ _ (LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA).2.2.1
  have hne12 := hne_of_d _ _ (LEAF_DOMAIN V [u0, u1, f i] hs hp hleafA).2.1
  have hne03 := hne_of_d _ _ (LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB).2.2.1
  have hne13 := hne_of_d _ _ (LEAF_DOMAIN V [u0, u1, f (i + 1)] hs hp hleafB).2.1
  have hvne := LEAF_RANK_SUC_INJ V u0 u1 w0 n f i hp hs hr hnc hn
  have hne0 : mcell 4 V [u0, u1, f i, f (i + 1)] ≠ ∅ := fun h0 =>
    hnn (by rw [BumpP4.MCELL4, h0]; exact measure_empty)
  have hVXc : VX V (ccCell V [u0, u1, f i]) = ({u0, u1, f i, f (i + 1)} : Set V3) := by
    rw [hcc4, HDTFNFZ (v := u0) (k := 4) hs hp hbar4 (BumpP4.MCELL4 V _) hnn, BumpP4.MCELL4,
      LEPJBDJ V _ 4 hs hp hbar4 (by omega) (by omega) hne0, TRUNCATE_SIMPLEX_EXPLICIT_3]
    ext; simp
  have heqVXd : VX V (ccCell V [u0, u1, f i]) \ ({u0, u1} : Set V3) = ({f i, f (i + 1)} : Set V3) :=
    by
    rw [hVXc]; ext q; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h2⟩ <;> tauto
    · rintro (rfl | rfl) <;> refine ⟨by tauto, ?_⟩
      · rintro (h | h) <;> [exact hne02 h.symm; exact hne12 h.symm]
      · rintro (h | h) <;> [exact hne03 h.symm; exact hne13 h.symm]
  have hedge : ∀ a b : V3, a ≠ b → a ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
      b ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
      ({a, b} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := fun a b hab ha hb => by
    rw [hcc4, BumpP4.MCELL4_EDGE V _ a b hp hs hnn hbar4]
    exact ⟨hab, fun z hz => by rcases hz with rfl | rfl <;> simpa using ‹_›⟩
  have key : (ccCell V [u0, u1, f i] ∈ mcellSet V ∧ ¬ nullSet (ccCell V [u0, u1, f i]) ∧
      ({u0, u1} : Set V3) ∈ criticalEdgeX V (ccCell V [u0, u1, f i]) ∧
      VX V (ccCell V [u0, u1, f i]) \ ({u0, u1} : Set V3) ∈ criticalEdgeX V (ccCell V [u0, u1, f i])
        ∧
      ∀ g ∈ edgeX V (ccCell V [u0, u1, f i]), g = ({u0, u1} : Set V3) ∨
        g = VX V (ccCell V [u0, u1, f i]) \ ({u0, u1} : Set V3) ∨
        g ∈ subcriticalEdgeX V (ccCell V [u0, u1, f i])) ↔
      (criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
        dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
        dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus) := by
    constructor
    · rintro ⟨-, -, ⟨p, q, hpq, -, hlo, hhi⟩, he', hall⟩
      rw [heqVXd] at he' hall
      obtain ⟨p', q', hpq', -, hlo', hhi'⟩ := he'
      have hsub : ∀ a b : V3, a ≠ b → a ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
          b ∈ ({u0, u1, f i, f (i + 1)} : Set V3) →
          ({a, b} : Set V3) ≠ {u0, u1} → ({a, b} : Set V3) ≠ {f i, f (i + 1)} →
          dist a b < 2 * hminus := fun a b hab ha hb hneA hneB => by
        rcases hall {a, b} (hedge a b hab ha hb) with h | h | ⟨x, y, hxy, -, hlt⟩
        · exact absurd h hneA
        · exact absurd h hneB
        · rw [← p25w3_dist_of_pair hxy.symm]; linarith [HL_2 x y]
      have np : ∀ a b c d : V3, (a ≠ c ∧ a ≠ d ∨ b ≠ c ∧ b ≠ d) → ({a, b} : Set V3) ≠ {c, d} :=
        fun _ _ _ _ h heq => by rcases Set.pair_eq_pair_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          tauto
      refine ⟨?_, ?_,
        hsub _ _ hne02 (by simp) (by simp) (np _ _ _ _ (Or.inr ⟨hne02.symm, hne12.symm⟩)) (np _ _ _
          _ (Or.inl ⟨hne02, hne03⟩)),
        hsub _ _ hne03 (by simp) (by simp) (np _ _ _ _ (Or.inr ⟨hne03.symm, hne13.symm⟩)) (np _ _ _
          _ (Or.inl ⟨hne02, hne03⟩)),
        hsub _ _ hne12 (by simp) (by simp) (np _ _ _ _ (Or.inr ⟨hne02.symm, hne12.symm⟩)) (np _ _ _
          _ (Or.inl ⟨hne12, hne13⟩)),
        hsub _ _ hne13 (by simp) (by simp) (np _ _ _ _ (Or.inr ⟨hne03.symm, hne13.symm⟩)) (np _ _ _
          _ (Or.inl ⟨hne12, hne13⟩))⟩
      · rw [p25w3_dist_of_pair hpq]; exact ⟨by linarith [HL_2 p q], by linarith [HL_2 p q]⟩
      · rw [p25w3_dist_of_pair hpq']; exact ⟨by linarith [HL_2 p' q'], by linarith [HL_2 p' q']⟩
    · rintro ⟨⟨s1l, s1r⟩, ⟨s2l, s2r⟩, s3, s4, s5, s6⟩
      refine ⟨hmsC, hnull,
        ⟨u0, u1, rfl, hedge u0 u1 h01 (by simp) (by simp),
          by linarith [HL_2 u0 u1], by linarith [HL_2 u0 u1]⟩,
        ⟨f i, f (i + 1), heqVXd, heqVXd ▸ hedge (f i) (f (i + 1)) hvne (by simp) (by simp),
          by linarith [HL_2 (f i) (f (i + 1))], by linarith [HL_2 (f i) (f (i + 1))]⟩, ?_⟩
      intro g hg
      obtain ⟨u, v, huv, huX, hvX, huvne⟩ := hg
      have hg' : ({u, v} : Set V3) ∈ edgeX V (ccCell V [u0, u1, f i]) := ⟨u, v, rfl, huX, hvX,
        huvne⟩
      have hm := (BumpP4.MCELL4_EDGE V _ u v hp hs hnn hbar4).mp (hcc4 ▸ hg')
      have hu4 : u = u0 ∨ u = u1 ∨ u = f i ∨ u = f (i + 1) := by simpa using hm.2 (by simp)
      have hv4 : v = u0 ∨ v = u1 ∨ v = f i ∨ v = f (i + 1) := by simpa using hm.2 (by simp)
      rw [huv, heqVXd]
      have mkSub : dist u v < 2 * hminus → ({u, v} : Set V3) ∈ subcriticalEdgeX V (ccCell V [u0, u1,
        f i]) :=
        fun hd => ⟨u, v, rfl, hg', by linarith [HL_2 u v]⟩
      rcases hu4 with rfl | rfl | rfl | rfl <;> rcases hv4 with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl huvne
        | exact Or.inl rfl | exact Or.inl (Set.pair_comm _ _)
        | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl (Set.pair_comm _ _))
        | exact Or.inr (Or.inr (mkSub (by simpa only [dist_comm] using s3)))
        | exact Or.inr (Or.inr (mkSub (by simpa only [dist_comm] using s4)))
        | exact Or.inr (Or.inr (mkSub (by simpa only [dist_comm] using s5)))
        | exact Or.inr (Or.inr (mkSub (by simpa only [dist_comm] using s6)))
  unfold betaBumpV1; simp only []
  by_cases hS : criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus
  · rw [ite_eq_left_iff.mpr fun h => absurd (key.mpr hS) h, ite_eq_left_iff.mpr fun h => absurd hS
    h,
      heqVXd, RADV2 u0 u1, RADV2 (f i) (f (i + 1))]
    unfold bump; ring
  · rw [ite_eq_right_iff.mpr fun h => absurd (key.mp h) hS, ite_eq_right_iff.mpr fun h => absurd h
    hS]

theorem CC_4_BETA_BUMP_0 (V : Set V3) (u0 u1 w0 : V3) (n : ℕ) (f : ℕ → V3) (i : ℕ)
    (hp : Packing V) (hs : saturated V) (hr : leaf_rank V [u0, u1] w0 n f)
    (hnc : ¬ Collinear3 u0 u1 w0) (hn : 1 < n) (h4 : cc_4 V u0 u1 f i)
    (hnot : ¬ (criticalEdgeY (dist u0 u1) ∧ criticalEdgeY (dist (f i) (f (i + 1))) ∧
      dist u0 (f i) < 2 * hminus ∧ dist u0 (f (i + 1)) < 2 * hminus ∧
      dist u1 (f i) < 2 * hminus ∧ dist u1 (f (i + 1)) < 2 * hminus)) :
    betaBumpV1 V {u0, u1} (ccCell V [u0, u1, f i]) = 0 := by
  rw [p25w3_betaBumpV1_cc4 V u0 u1 w0 n f i hp hs hr hnc hn h4]; simp [hnot]

theorem critical_edgeX_critical_edge_y (V : Set V3) (X : Set V3) (u v : V3) :
    ({u, v} : Set V3) ∈ criticalEdgeX V X ↔
      ({u, v} : Set V3) ∈ edgeX V X ∧ criticalEdgeY (dist u v) := by
  refine ⟨fun ⟨u', v', huv, hmem, h1, h2⟩ => ?_, fun ⟨hmem, h1, h2⟩ =>
    ⟨u, v, rfl, hmem, by linarith [HL_2 u v], by linarith [HL_2 u v]⟩⟩
  rcases pair_eq_pair_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hmem, by linarith [HL_2 u v], by linarith [HL_2 u v]⟩
  · exact ⟨hmem, by rw [dist_comm]; linarith [HL_2 v u], by rw [dist_comm]; linarith [HL_2 v u]⟩

end Kepler.Text
end
