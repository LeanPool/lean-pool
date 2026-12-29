/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverT
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverF
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverQ
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimI

/-! ## 35. The base and its long leaves -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Surf
open Walks (vis met hit mem_met met_mono hit_le hit_new hit_pos lt_of_lt_hit le_card_hit)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} [NeZero p]
  {R : Frame F x₀ K (8 * p)} (o : R.Sheet) {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : ((8 * p : ℕ) : ZMod p) = 0}
  {E : D.Quads h P} {t₀ η t : ℝ} (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
  (hRU : ∀ i, R.W i ⊆ U) (Z : SegData R hn E t₀ η t) (Tu : Tuned E t₀ η)
  (hF : ContDiff ℝ (⊤ : ℕ∞) F)
  (hdet : ∀ w ∈ F^[8 * p] ⁻¹' U, 0 ≤ (fderiv ℝ F^[8 * p] w).det) {κ w Wout : ℝ}
  (hd : Height.DilLE F U (8 * p) κ) (hκ : 1 ≤ κ) (hκ' : κ ≤ 1.05) (hw : 0 < w)
  (h1 : ∀ i, lw i ≤ κ * w) (h2 : ∀ i, w / (2 * κ) ≤ lw i) (hv : ∑ a, D.XV a ≤ Wout)

/-- the base -/
abbrev Bs : Walks.Base p κ w Wout Cerr := (Z.trimmed T H Tu hF hdet).base hF hd hκ hκ' hw h1 h2 hv

local notation "𝐁" => Bs T H Z Tu hF hdet hd hκ hκ' hw h1 h2 hv
local notation "𝐘" => geo o hn T H hRU
local notation "𝐍" => mid o hn T H hRU (SegData.toCovers Z)

include T H in
lemma dvis_meas (i : ℕ) (q : Option R.Disk) :
    MeasurableSet {ℓ : Z.L | i ≤ Z.N ℓ ∧ vis Prod.fst Z.sTgt (fun i => Z.cls ℓ i) i = q} :=
  by
  cases i with
  | zero =>
    convert cls_meas T H Z 0 {s | some s.1 = q} using 1
    ext ℓ; exact ⟨fun h => ⟨Z.N_pos ℓ ℓ.property, h.2⟩, fun h => ⟨Nat.zero_le _, h.2⟩⟩
  | succ i => exact cls_meas T H Z i {s | Z.sTgt s = q}

/-- **The long leaves form a measurable set.** -/
theorem long_meas (m : ℕ) (a : ℕ → ℝ) : MeasurableSet {ℓ : Z.L | ℓ ∈ (𝐁).Long m a} :=
  by
  have : Countable R.Disk := SegData.countable_disk
  have hV := dvis_meas T H Z
  have e1 :
    {ℓ : Z.L | ℓ ∈ (𝐁).Rejected m a} =
      ⋃ n,
        ⋃ k ∈ Iic m,
          {ℓ : Z.L | n ≤ Z.N ℓ ∧ #(met (vis Prod.fst Z.sTgt (fun i => Z.cls ℓ i)) n) = k} ∩
            {ℓ | n < Z.N ℓ ∧ Z.cls ℓ n ∈ {s | ¬(𝐁).Allowed (a k) s}} :=
    by
    ext ℓ; simp only [mem_iUnion]; constructor
    · rintro ⟨n, h1, h2, h3⟩; exact ⟨n, _, h2, ⟨le_of_lt h1, rfl⟩, h1, h3⟩
    · rintro ⟨n, k, h2, ⟨-, rfl⟩, h1, h3⟩; exact ⟨n, h1, h2, h3⟩
  have e2 :
    {ℓ : Z.L | ℓ ∈ (𝐁).Reaches m} =
      ⋃ n,
        {ℓ : Z.L |
          n ≤ Z.N ℓ ∧ m + 1 ≤ #(met (vis Prod.fst Z.sTgt (fun i => Z.cls ℓ i)) n)} :=
    by ext ℓ; simp only [mem_iUnion]; rfl
  have e3 :
    {ℓ : Z.L | ℓ ∈ (𝐁).Long m a} =
      {ℓ : Z.L | ℓ ∈ (𝐁).Rejected m a}ᶜ ∩ {ℓ : Z.L | ℓ ∈ (𝐁).Reaches m} :=
    rfl
  rw [e3, e1, e2]
  refine
    (MeasurableSet.iUnion fun n =>
          MeasurableSet.biUnion (to_countable _) fun k _ => ?_).compl.inter
      (MeasurableSet.iUnion fun n => ?_)
  · exact
      (upTo hV n (Φ := fun v => #(met v n) = k) fun v v' h => by
        rw [met_congr h]
        exact id).inter
        (cls_meas T H Z n _)
  · exact
      upTo hV n (Φ := fun v => m + 1 ≤ #(met v n)) fun v v' h => by
        rw [met_congr h]
        exact id

variable {pos : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o} (hmp : Measurable pos)
  (hpos : ∀ ℓ, IsLifts o Z ℓ fun i y => pos (i, ℓ, y))

local notation "𝐒" => sys T H hRU hpos

variable {o Z}
/-- the walk upstairs lies over the walk downstairs -/
lemma vv_down (ℓ : Z.L × Fin (R.deg o)) {i : ℕ} (hi : i ≤ Z.N ℓ.1) :
    (vv T H hRU hpos ℓ i).map (R.down o) = vis Prod.fst Z.sTgt (fun i => Z.cls ℓ.1 i) i :=
  by
  cases i with
  | zero =>
    change some ((𝐍).down (useg T H hRU hpos ℓ 0).src) = some (Z.cls ℓ.1 0).1
    rw [← (𝐍).sdown_fst, useg_down T H hRU hpos ℓ (Z.N_pos ℓ.1 ℓ.1.property)]
  | succ
    i =>
    change ((useg T H hRU hpos ℓ i).tgt).map (R.down o) = Z.sTgt (Z.cls ℓ.1 i)
    rw [tgt_sdown, useg_down T H hRU hpos ℓ hi]

variable {m : ℕ} {a : ℕ → ℝ}
lemma long_hits {ℓ : Z.L × Fin (R.deg o)} (hℓ : ℓ.1 ∈ (𝐁).Long m a) {j : ℕ} (hj : j ≤ m) :
    (𝐒).Hits ℓ j := by
  classical
  obtain ⟨k, hk, h3⟩ := hℓ.2
  refine ⟨k, hk, (Nat.succ_le_succ hj).trans (h3.trans ?_)⟩
  refine
    le_trans (Finset.card_le_card fun Y hY => ?_) (Finset.card_image_le (f := R.down o))
  obtain ⟨i, hi, h4⟩ := mem_met.1 hY
  have h5 := vv_down T H hRU hpos ℓ (hi.trans hk)
  obtain ⟨I, hI, e⟩ := Option.map_eq_some_iff.1 (h5.trans h4)
  exact Finset.mem_image.2 ⟨I, mem_met.2 ⟨i, hi, hI⟩, e⟩

/-! ## 36. Measurability of the classes -/

lemma cir_fin (I : R.Isl o) : Finite ((𝐘).rim.Cir I) := (Geo.Cir.card (Y := 𝐘) I).1

include hmp in
lemma st_meas : Measurable (𝐒).st := by
  have h1 := at_meas o Z hmp (f := fun ℓ => Z.a ℓ) (Z.meas_a.comp measurable_subtypeVal)
  convert h1 using 1
  funext ℓ; exact congrArg (gm o Z pos ℓ) (Z.c_zero ℓ.1 ℓ.1.property)

include hmp in
/-- `coord_meas` -/
theorem coord_measurable : Measurable ((𝐒).coord (𝐘).rim) := by
  have := (𝐘).fin
  exact coord_meas _ _ (cir_fin T H hRU) (st_meas T H hRU hmp hpos)

lemma st_intr {ℓ : Z.L × Fin (R.deg o)} (h3 : (𝐒).Hits ℓ 1) (I : R.Isl o) :
    (𝐒).st ℓ ∉ (𝐘).arch.intr I :=
  by
  obtain ⟨h4, h5, h6⟩ := hit_seg T H hRU hpos ℓ le_rfl h3
  have h7 :=
    seg_S0 T H hRU hpos ℓ (Z.N_pos ℓ.1 ℓ.1.property) (h6 0 h4) (c_mem ℓ (Z.N_pos ℓ.1 ℓ.1.property))
  exact ((𝐘).arch.mem_S.1 h7).2 I (by simp)

/-- the leaves with given vertices -/
def Lab (m : ℕ) (a : ℕ → ℝ) (I₀ : Option (R.Isl o)) (h' : Fin m → Option (R.Isl o)) :
    Set (Z.L × Fin (R.deg o)) :=
  {ℓ |
    ℓ.1 ∈ (𝐁).Long m a ∧
      vv T H hRU hpos ℓ 0 = I₀ ∧
        ∀ j : Fin m, vv T H hRU hpos ℓ (hit (vv T H hRU hpos ℓ) (j + 1)) = h' j}

include hmp in
lemma lab_meas (I₀ : Option (R.Isl o)) (h' : Fin m → Option (R.Isl o)) :
    MeasurableSet (Lab T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos m a I₀ h') :=
  by
  have := (𝐘).fin
  have hV := vv_meas o T H hRU Z hmp hpos
  have hL : MeasurableSet {ℓ : Z.L × Fin (R.deg o) | ℓ.1 ∈ (𝐁).Long m a} :=
    (long_meas T H Z Tu hF hdet hd hκ hκ' hw h1 h2 hv m a).preimage measurable_fst
  have e :
    Lab T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos m a I₀ h' =
      ({ℓ | ℓ.1 ∈ (𝐁).Long m a} ∩ {ℓ | 0 ≤ Z.N ℓ.1 ∧ vv T H hRU hpos ℓ 0 = I₀}) ∩
        ⋂ j : Fin m,
          ({ℓ | ℓ.1 ∈ (𝐁).Long m a}ᶜ ∪
            {ℓ |
              ℓ ∈ {ℓ : Z.L × Fin (R.deg o) | ℓ.1 ∈ (𝐁).Long m a} ∧
                vv T H hRU hpos ℓ (hit (vv T H hRU hpos ℓ) (j + 1)) = h' j}) :=
    by
    ext ℓ; simp only [mem_inter_iff, mem_iInter]; constructor
    · rintro ⟨h3, h4, h5⟩; exact ⟨⟨h3, Nat.zero_le _, h4⟩, fun j => .inr ⟨h3, h5 j⟩⟩
    · rintro ⟨⟨h3, -, h4⟩, h5⟩;
      exact ⟨h3, h4, fun j => ((h5 j).resolve_left fun h => h h3).2⟩
  rw [e]
  exact
    (hL.inter (hV 0 I₀)).inter
      (MeasurableSet.iInter fun j =>
        hL.compl.union
          (meas_at_hit hV hL
            (fun ℓ hℓ =>
              long_hits T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos hℓ (by omega))
            _))

include hmp in
/-- `meas_label` -/
theorem meas_label (hR : RectFact) (I₀ : Option (R.Isl o)) (h' : Fin m → Option (R.Isl o))
    (c c' : Fin m → Set (Z.L × Fin (R.deg o))) :
    MeasurableSet
      {ℓ : Z.L × Fin (R.deg o) |
        ℓ.1 ∈ (𝐁).Long m a ∧
          vv T H hRU hpos ℓ 0 = I₀ ∧
            ∀ j : Fin m,
              vv T H hRU hpos ℓ (hit (vv T H hRU hpos ℓ) (j + 1)) = h' j ∧
                (𝐒).pcls (𝐘).rim (j + 1) ℓ = c j ∧ (𝐒).lcls (𝐘).rim (j + 1) ℓ = c' j} :=
  by
  have hM := lab_meas T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hmp hpos (a := a) I₀ h'
  have := Fol.sbl Z.L (R.deg o) Z.meas_L
  have e :
    {ℓ : Z.L × Fin (R.deg o) |
        ℓ.1 ∈ (𝐁).Long m a ∧
          vv T H hRU hpos ℓ 0 = I₀ ∧
            ∀ j : Fin m,
              vv T H hRU hpos ℓ (hit (vv T H hRU hpos ℓ) (j + 1)) = h' j ∧
                (𝐒).pcls (𝐘).rim (j + 1) ℓ = c j ∧ (𝐒).lcls (𝐘).rim (j + 1) ℓ = c' j} =
      {ℓ |
        ℓ ∈ Lab T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos m a I₀ h' ∧
          ∀ j : Fin m,
            (𝐒).pcls (𝐘).rim (j + 1) ℓ = c j ∧ (𝐒).lcls (𝐘).rim (j + 1) ℓ = c' j} :=
    by
    ext ℓ
    exact
      ⟨fun ⟨h3, h4, h5⟩ => ⟨⟨h3, h4, fun j => (h5 j).1⟩, fun j => (h5 j).2⟩,
        fun ⟨⟨h3, h4, h5⟩, h6⟩ => ⟨h3, h4, fun j => ⟨h5 j, h6 j⟩⟩⟩
  rw [e]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · convert hM using 1; ext ℓ; exact ⟨fun h => h.1, fun h => ⟨h, fun j => j.elim0⟩⟩
  refine
    Sys.meas_cls hR (planeCov_GS R o) (coord_measurable T H hRU hmp hpos)
      (fun I κ => (st_meas T H hRU hmp hpos) ((((𝐘).rim.ring I κ).closed).measurableSet))
      (fun ℓ I h3 => st_intr T H hRU hpos h3 I) hm hM
      (fun ℓ hℓ => long_hits T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos hℓ.1 le_rfl)
      (fun ℓ hℓ ℓ' hℓ' j hj hjm => ?_) c c'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (hℓ.2.2 ⟨j, hjm⟩).trans (hℓ'.2.2 ⟨j, hjm⟩).symm

include hmp in
/-- `meas_term` -/
theorem meas_term {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    MeasurableSet
      {z : (Z.L × Fin (R.deg o)) × ℝ |
        z.1.1 ∈ (𝐁).Long m a ∧ z.2 ∈ (𝐁).piece z.1.1 (hit (vv T H hRU hpos z.1) k - 1)} :=
  by
  have := (𝐘).fin
  have hV := vv_meas o T H hRU Z hmp hpos
  have hL : MeasurableSet {ℓ : Z.L × Fin (R.deg o) | ℓ.1 ∈ (𝐁).Long m a} :=
    (long_meas T H Z Tu hF hdet hd hκ hκ' hw h1 h2 hv m a).preimage measurable_fst
  have e :
    {z : (Z.L × Fin (R.deg o)) × ℝ |
        z.1.1 ∈ (𝐁).Long m a ∧ z.2 ∈ (𝐁).piece z.1.1 (hit (vv T H hRU hpos z.1) k - 1)} =
      ⋃ i,
        (Prod.fst ⁻¹'
            {ℓ |
              ℓ ∈ {ℓ : Z.L × Fin (R.deg o) | ℓ.1 ∈ (𝐁).Long m a} ∧
                hit (vv T H hRU hpos ℓ) k = i + 1 ∧
                  vv T H hRU hpos ℓ (i + 1) ∈ (univ : Set (Option (R.Isl o)))}) ∩
          ({z | i < Z.N z.1.1} ∩
            {z |
              (if i < Z.N z.1.1 then Z.c z.1.1 i else 0) < z.2 ∧
                z.2 < if i < Z.N z.1.1 then Z.d z.1.1 i else 0}) :=
    by
    ext ⟨ℓ, y⟩; simp only [mem_iUnion]; constructor
    · rintro ⟨h3, h4⟩
      have h5 := long_hits T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos h3 hkm
      obtain ⟨h6, h7, -⟩ := hit_seg T H hRU hpos ℓ hk h5
      refine
        ⟨hit (vv T H hRU hpos ℓ) k - 1,
          ⟨h3, by change hit (vv T H hRU hpos ℓ) k = _; omega, mem_univ _⟩, ?_⟩
      have h8 : hit (vv T H hRU hpos ℓ) k - 1 < Z.N ℓ.1 := by omega
      change y ∈ (if hit (vv T H hRU hpos ℓ) k - 1 < Z.N ℓ.1 then Ioo _ _ else ∅) at h4
      rw [ite_eq_left h8] at h4
      refine ⟨h8, ?_⟩
      change
        (if hit (vv T H hRU hpos ℓ) k - 1 < Z.N ℓ.1 then _ else (0 : ℝ)) < y ∧
          y < if hit (vv T H hRU hpos ℓ) k - 1 < Z.N ℓ.1 then _ else 0
      rw [ite_eq_left h8, ite_eq_left h8]; exact h4
    · rintro ⟨i, ⟨h3, h4, -⟩, h5, h6⟩
      replace h4 : hit (vv T H hRU hpos ℓ) k = i + 1 := h4
      replace h5 : i < Z.N ℓ.1 := h5
      change
        (if i < Z.N ℓ.1 then Z.c ℓ.1 i else (0 : ℝ)) < y ∧
          y < (if i < Z.N ℓ.1 then Z.d ℓ.1 i else 0) at h6
      rw [ite_eq_left h5, ite_eq_left h5] at h6
      refine ⟨h3, ?_⟩
      change y ∈ (if hit (vv T H hRU hpos ℓ) k - 1 < Z.N ℓ.1 then Ioo _ _ else ∅)
      rw [h4, Nat.add_sub_cancel, ite_eq_left h5]; exact h6
  rw [e]
  refine
    MeasurableSet.iUnion fun i =>
      (measurable_fst
            (meas_hit hV hL
              (fun ℓ hℓ => long_hits T H hRU Tu hF hdet hd hκ hκ' hw h1 h2 hv hpos hℓ hkm) _
              _)).inter
        (((N_lt_meas T H Z i).preimage
              (by fun_prop : Measurable fun z : (Z.L × Fin (R.deg o)) × ℝ => z.1.1)).inter
          ?_)
  exact
    (measurableSet_lt
          ((c_meas T H Z i).comp
            (by fun_prop : Measurable fun z : (Z.L × Fin (R.deg o)) × ℝ => z.1.1))
          measurable_snd).inter
      (measurableSet_lt measurable_snd
        ((d_meas T H Z i).comp
          (by fun_prop : Measurable fun z : (Z.L × Fin (R.deg o)) × ℝ => z.1.1)))

end MLC.SCov
