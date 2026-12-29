/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsL
public import LeanPool.MandelbrotLocalConnectivity.CtW
public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverU

/-!
# Test metrics and measurability for the lifted escaping leaves

After `MLC/SurfaceCoverS.lean`, section 34 of `SurfaceCoverT` and `SurfaceCoverU.lean`, for
`EscData`. Section 32 of `SurfaceCoverT` is general and is used as it is.
* **`utest`**: the test metric of an arc, pushed to the base `U`; the field `utest` of `Ct.Cover`.
  It says nothing about the last segment, which has no projection.
* `vv_meas`: the walks upstairs are measurable. `long_meas`: so are the long leaves of
  `EscData.base`.
* **`long_hits`**: a long leaf has `m` hits upstairs.
* **`coord_measurable`**, **`meas_label`**, **`meas_term`**: the measurability fields of `Ct.Cover`.
-/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Finset

noncomputable section
namespace MLC.Ct
open Funnel (S isOpen_S S_mono)
open MLC.Surf MLC.Tw MLC.SCov
open Walks (vis met hit mem_met met_mono hit_le hit_new hit_pos lt_of_lt_hit le_card_hit)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : FrameS F x₀ K n} {o : R.Sheet} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce} {φ : ℂ → ℂ} {V : Set ℂ}
  {Γ : Lifts D φ V (K n)} {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ}
  (T : StripsS R U h P) (H : FineS R U h P t₀ η t) (hRU : ∀ i, R.W i ⊆ U)
  (hV : V = ft F 0 n ⁻¹' U) (hF : DifferentiableOn ℂ (ft F 0 n) V)
  {Z : EscData R hn h P Γ t₀ η t} {pos : Fin (R.mdeg o) × (Z.L × ℝ) → R.Sg o}
  (hmp : Measurable pos) (hpos : ∀ ℓ, LiftsS o Z ℓ fun i y => pos (i, ℓ, y))

local notation "𝐘" => geo o T H hRU
local notation "𝐍" => mid o T H hRU Z.toCoversS

/-! ## The test metrics -/

include H in
/-- **2.3(a) on the base** -/
theorem utest (Tu : Tuned E t₀ η) (α : Fin D.m × Bool) :
    ∃ ρ : ℂ → ℝ≥0∞,
      Measurable ρ ∧
        ∫⁻ y in U, ρ y ^ 2 ≤ ENNReal.ofReal (D.XH α.1 + 3) ∧
          ∀ (ℓ : Z.L × Fin (R.mdeg o)) (i : ℕ),
            i < Z.N ℓ.1 →
              Z.proj E t (Z.cls ℓ.1 i) = some α →
                1 ≤
                  ((folS o Z T.hU hV hF hmp hpos).flow zero_le_one).len (ρ ∘ R.GS o) ℓ
                    (Z.piece ℓ.1 i) :=
  by
  obtain ⟨σ, hσ, hσ', h1⟩ := Tu.test α
  obtain ⟨ρ, r1, r2, r3⟩ :=
    push (isOpen_S (h (D.src α))) (T.cov (D.src α)).holo (fun z hz => T.P_deriv _ hz)
      (T.cov (D.src α)).holo.continuousOn (g := id) (fun z _ => rfl)
      (fun _ _ => differentiableAt_id) (W := U)
      (fun w _ => by rw [fderiv_id, ContinuousLinearMap.det]; simp)
      (isOpen_S (h (D.src α))).measurableSet subset_rfl T.hU.measurableSet
      (fun z hz => (T.maps _ hz).1) hσ
  have hAN : AN id U = volume.restrict U :=
    by
    have : ∀ w : ℂ, ENNReal.ofReal (fderiv ℝ (id : ℂ → ℂ) w).det = 1 := fun w => by
      rw [fderiv_id, ContinuousLinearMap.det]; simp
    simp only [AN, this]; exact withDensity_one
  rw [hAN] at r2
  refine ⟨ρ, r1, r2.trans hσ', fun ℓ i hi hα => ?_⟩
  obtain ⟨hsrc, m, hm⟩ := Z.proj_spec hα
  have hcls :
    Z.cls ℓ.1 i =
      ((Z.cls ℓ.1 i).1,
        some (orb (Z.k (Z.cls ℓ.1 i).1) ((fun z : ℂ => z + m) '' CC E t α))) :=
    Prod.ext rfl hm
  obtain ⟨h4, h5, l, hl⟩ := Z.lift_CC H ℓ.1.property E hcls
  rw [← h4] at hsrc hl
  rw [hsrc] at h1 r3
  have h6 :=
    Z.test_len T H hV hF ℓ.1.property E h5 h1 hl (ρ := fun w => ρ (ft F 0 n w)) fun z hz =>
      by
      have h7 : z - m ∈ S (h (Z.src ℓ.1 i).val.1) := by
        simpa [sub_eq_add_neg] using add_S hz (-m)
      have h8 := r3 _ h7
      have h9 := T.P_int _ hz (-m); have h10 := T.deriv_int _ hz (-m)
      rw [Int.cast_neg, ← sub_eq_add_neg] at h9 h10
      rw [h9, h10] at h8
      rw [Z.g_Q _ _ hz]; exact h8
  refine h6.trans (setLIntegral_mono' (Z.meas_piece _ _) fun y hy => le_of_eq ?_)
  have h7 : y ∈ Ico (Z.a ℓ.1) (Γ.s ℓ.1) := by
    rw [EscData.piece, ite_eq_left hi] at hy; exact Z.piece_sub ℓ.1.property hi
        (Ioo_subset_Ico_self hy)
  rw [folS_speed o Z T.hU hV hF hmp hpos h7]
  change _ = ρ (R.GS o (gmS o Z pos ℓ y)) * _
  rw [gmS_G hpos ℓ h7]; rfl

/-! ## Measurability of the walks of the lifted leaves -/

variable (Z) in
include T H in
lemma N_lt_meas (i : ℕ) : MeasurableSet {ℓ : Z.L | i < Z.N ℓ} := by
  convert measurable_subtypeVal (Z.meas_N T H i) using 1
  ext ℓ; exact ⟨fun h => ⟨ℓ.property, h⟩, fun h => h.2⟩

variable (Z) in
include T H in
lemma cls_meas (i : ℕ) (A : Set (R.Disk × Option (Set ℂ))) :
    MeasurableSet {ℓ : Z.L | i < Z.N ℓ ∧ Z.cls ℓ i ∈ A} :=
  by
  convert measurable_subtypeVal (Z.meas_cls T H i A) using 1
  ext ℓ; exact ⟨fun h => ⟨ℓ.property, h⟩, fun h => h.2⟩

variable (Z) in
include T H in
lemma c_meas (i : ℕ) : Measurable fun ℓ : Z.L => if i < Z.N ℓ then Z.c ℓ i else 0 := by
  refine measurable_of_Iio fun w => ?_
  have h1 : MeasurableSet {ℓ : Z.L | i < Z.N ℓ ∧ Z.c ℓ i < w} := by
    convert measurable_subtypeVal (Z.meas_c T H i w) using 1
    ext ℓ; exact ⟨fun h => ⟨ℓ.property, h⟩, fun h => h.2⟩
  convert h1.union ((N_lt_meas T H Z i).compl.inter (MeasurableSet.const ((0 : ℝ) < w))) using 1
  ext ℓ
  by_cases h : i < Z.N ℓ <;> simp [h]

variable (Z) in
include T H in
lemma d_meas (i : ℕ) : Measurable fun ℓ : Z.L => if i < Z.N ℓ then Z.d ℓ i else 0 := by
  refine measurable_of_Ioi fun w => ?_
  have h1 : MeasurableSet {ℓ : Z.L | i < Z.N ℓ ∧ w < Z.d ℓ i} := by
    convert measurable_subtypeVal (Z.meas_d T H i w) using 1
    ext ℓ; exact ⟨fun h => ⟨ℓ.property, h⟩, fun h => h.2⟩
  convert h1.union ((N_lt_meas T H Z i).compl.inter (MeasurableSet.const (w < (0 : ℝ)))) using 1
  ext ℓ
  by_cases h : i < Z.N ℓ <;> simp [h]

include hmp in
lemma at_meas {f : Z.L → ℝ} (hf : Measurable f) :
    Measurable fun ℓ : Z.L × Fin (R.mdeg o) => gmS o Z pos ℓ (f ℓ.1) :=
  hmp.comp (by fun_prop)

include T H hmp in
lemma atc_meas (i : ℕ) {A : Set (R.Sg o)} (hA : MeasurableSet A) :
    MeasurableSet
      {ℓ : Z.L × Fin (R.mdeg o) | i < Z.N ℓ.1 ∧ gmS o Z pos ℓ (Z.c ℓ.1 i) ∈ A} :=
  by
  convert
    ((N_lt_meas T H Z i).preimage measurable_fst).inter
      (at_meas hmp (c_meas T H Z i) hA) using
    1
  ext ℓ; refine and_congr_right fun h => ?_
  rw [mem_preimage, ite_eq_left (show i < Z.N ℓ.1 from h)]

include T H hmp in
lemma atd_meas (i : ℕ) {A : Set (R.Sg o)} (hA : MeasurableSet A) :
    MeasurableSet
      {ℓ : Z.L × Fin (R.mdeg o) | i < Z.N ℓ.1 ∧ gmS o Z pos ℓ (Z.d ℓ.1 i) ∈ A} :=
  by
  convert
    ((N_lt_meas T H Z i).preimage measurable_fst).inter
      (at_meas hmp (d_meas T H Z i) hA) using
    1
  ext ℓ; refine and_congr_right fun h => ?_
  rw [mem_preimage, ite_eq_left (show i < Z.N ℓ.1 from h)]

include hmp in
/-- the walks upstairs are measurable -/
lemma vv_meas (i : ℕ) (q : Option (R.Isl o)) :
    MeasurableSet {ℓ : Z.L × Fin (R.mdeg o) | i ≤ Z.N ℓ.1 ∧ vv T H hRU hV hpos ℓ i = q} :=
  by
  have hI : ∀ I, MeasurableSet ((𝐘).arch.isle I) := fun I =>
    ((𝐘).arch.closed I).measurableSet
  cases i with
  |
    zero =>
    have h1 :
      ∀ ℓ : Z.L × Fin (R.mdeg o),
        ∀ I,
          vv T H hRU hV hpos ℓ 0 = some I ↔ gmS o Z pos ℓ (Z.c ℓ.1 0) ∈ (𝐘).arch.isle I :=
      fun ℓ I =>
      by
      obtain ⟨J, -, hJ⟩ := exists_src T H hRU hpos ℓ (Z.N_pos ℓ.1 ℓ.1.property)
      have h2 : vv T H hRU hV hpos ℓ 0 = some J :=
        congrArg some (useg_src T H hRU hV hpos ℓ hJ)
      rw [h2]
      exact
        ⟨fun e => Option.some.inj e ▸ hJ, fun h => congrArg some ((𝐘).arch.disj _ _ _ hJ h)⟩
    rcases q with _ | I
    · convert MeasurableSet.empty using 1
      ext ℓ; simp [vv, vis]
    · convert atc_meas T H hmp 0 (hI I) using 1
      ext ℓ; rw [mem_ofPred_eq, h1];
      exact ⟨fun h => ⟨Z.N_pos ℓ.1 ℓ.1.property, h.2⟩, fun h => ⟨Nat.zero_le _, h.2⟩⟩
  | succ
    i =>
    have hN : MeasurableSet {ℓ : Z.L × Fin (R.mdeg o) | i + 1 < Z.N ℓ.1} :=
      (N_lt_meas T H Z (i + 1)).preimage measurable_fst
    rcases q with _ | I
    · convert
        ((N_lt_meas T H Z i).preimage (measurable_fst (β := Fin (R.mdeg o)))).inter
          hN.compl using
        1
      ext ℓ; refine and_congr_right fun h => ?_
      constructor
      · intro e h1
        obtain ⟨J, -, hJ⟩ := exists_tgt T H hRU hpos ℓ h1
        have := useg_tgt T H hRU hV hpos ℓ h1 hJ
        rw [show (useg T H hRU hV hpos ℓ i).tgt = none from e] at this; cases this
      · intro e; exact useg_tgt_none T H hRU hV hpos ℓ e
    · convert hN.inter (atd_meas T H hmp i (hI I)) using 1
      ext ℓ; constructor
      · rintro ⟨h, e⟩
        have h1 : i + 1 < Z.N ℓ.1 := by
          by_contra h2
          have := useg_tgt_none T H hRU hV hpos ℓ h2
          rw [show (useg T H hRU hV hpos ℓ i).tgt = some I from e] at this; cases this
        obtain ⟨J, -, hJ⟩ := exists_tgt T H hRU hpos ℓ h1
        have h2 := useg_tgt T H hRU hV hpos ℓ h1 hJ
        rw [show (useg T H hRU hV hpos ℓ i).tgt = some I from e] at h2
        obtain rfl := Option.some.inj h2
        exact ⟨h1, h, hJ⟩
      · rintro ⟨h1, h, hJ⟩
        exact ⟨h, useg_tgt T H hRU hV hpos ℓ h1 hJ⟩

local notation "𝐒" => sys T H hRU hV hpos

include hmp in
lemma st_meas : Measurable (𝐒).st := by
  have h1 := at_meas hmp (f := fun ℓ => Z.a ℓ) (Z.meas_a.comp measurable_subtypeVal)
  convert h1 using 1
  funext ℓ; exact congrArg (gmS o Z pos ℓ) (Z.c_zero ℓ.1 ℓ.1.property)

include hmp in
/-- `coord_meas` -/
theorem coord_measurable : Measurable ((𝐒).coord (𝐘).rim) := by
  have := (𝐘).fin
  exact coord_meas _ _ (cir_fin o T H hRU) (st_meas T H hRU hV hmp hpos)

/-! ## The long leaves -/

variable (Tu : Tuned E t₀ η) {N : ℕ} (hN : n = N * p) {w Wout : ℝ} (hw : 0 < w)
  (h1 : ∀ i, lw i ≤ 1 * w) (hv : ∑ a, D.XV a ≤ Wout)

variable (Z) in
/-- the base -/
abbrev BE : Base p N (2 ^ N) 1 w Wout Ce := Z.base T H Tu hN hV hF hw h1 hv

local notation "𝐁" => BE T H hV hF Z Tu hN hw h1 hv

variable (Z) in
include T H in
lemma dvis_meas (i : ℕ) (q : Option R.Disk) :
    MeasurableSet
      {ℓ : Z.L | i ≤ Z.N ℓ ∧ vis Prod.fst (Z.sTgt t) (fun i => Z.cls ℓ i) i = q} :=
  by
  cases i with
  | zero =>
    convert cls_meas T H Z 0 {s | some s.1 = q} using 1
    ext ℓ; exact ⟨fun h => ⟨Z.N_pos ℓ ℓ.property, h.2⟩, fun h => ⟨Nat.zero_le _, h.2⟩⟩
  | succ i => exact cls_meas T H Z i {s | Z.sTgt t s = q}

/-- **The long leaves form a measurable set.** -/
theorem long_meas (m : ℕ) (a : ℕ → ℝ) : MeasurableSet {ℓ : Z.L | ℓ ∈ (𝐁).Long m a} :=
  by
  have : Countable R.Disk := countable_disk
  have hV' := dvis_meas T H Z
  have e1 :
    {ℓ : Z.L | ℓ ∈ (𝐁).Rejected m a} =
      ⋃ n,
        ⋃ k ∈ Iic m,
          {ℓ : Z.L |
              n ≤ Z.N ℓ ∧ #(met (vis Prod.fst (Z.sTgt t) (fun i => Z.cls ℓ i)) n) = k} ∩
            {ℓ | n < Z.N ℓ ∧ Z.cls ℓ n ∈ {s | ¬(𝐁).Allowed (a k) s}} :=
    by
    ext ℓ; simp only [mem_iUnion]; constructor
    · rintro ⟨n, h1, h2, h3⟩; exact ⟨n, _, h2, ⟨le_of_lt h1, rfl⟩, h1, h3⟩
    · rintro ⟨n, k, h2, ⟨-, rfl⟩, h1, h3⟩; exact ⟨n, h1, h2, h3⟩
  have e2 :
    {ℓ : Z.L | ℓ ∈ (𝐁).Reaches m} =
      ⋃ n,
        {ℓ : Z.L |
          n ≤ Z.N ℓ ∧ m + 1 ≤ #(met (vis Prod.fst (Z.sTgt t) (fun i => Z.cls ℓ i)) n)} :=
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
      (upTo hV' n (Φ := fun v => #(met v n) = k) fun v v' h => by
            rw [met_congr h]
            exact id).inter
        (cls_meas T H Z n _)
  · exact
      upTo hV' n (Φ := fun v => m + 1 ≤ #(met v n)) fun v v' h => by
        rw [met_congr h]
        exact id

/-- the walk upstairs lies over the walk downstairs -/
lemma vv_down (ℓ : Z.L × Fin (R.mdeg o)) {i : ℕ} (hi : i ≤ Z.N ℓ.1) :
    (vv T H hRU hV hpos ℓ i).map (R.down o) =
      vis Prod.fst (Z.sTgt t) (fun i => Z.cls ℓ.1 i) i :=
  by
  cases i with
  | zero =>
    change some ((𝐍).down (useg T H hRU hV hpos ℓ 0).src) = some (Z.cls ℓ.1 0).1
    rw [← (𝐍).sdown_fst, useg_down T H hRU hV hpos ℓ (Z.N_pos ℓ.1 ℓ.1.property)]
  | succ
    i =>
    change ((useg T H hRU hV hpos ℓ i).tgt).map (R.down o) = Z.sTgt t (Z.cls ℓ.1 i)
    rw [tgt_sdown o T H hRU Z.toCoversS, useg_down T H hRU hV hpos ℓ hi]

variable {m : ℕ} {a : ℕ → ℝ}
/-- a long leaf has `m` hits -/
theorem long_hits {ℓ : Z.L × Fin (R.mdeg o)} (hℓ : ℓ.1 ∈ (𝐁).Long m a) {j : ℕ}
    (hj : j ≤ m) : (𝐒).Hits ℓ j :=
  by
  classical
  obtain ⟨k, hk, h3⟩ := hℓ.2
  refine ⟨k, hk, (Nat.succ_le_succ hj).trans (h3.trans ?_)⟩
  refine
    le_trans (Finset.card_le_card fun Y hY => ?_) (Finset.card_image_le (f := R.down o))
  obtain ⟨i, hi, h4⟩ := mem_met.1 hY
  have h5 := vv_down T H hRU hV hpos ℓ (hi.trans hk)
  obtain ⟨I, hI, e⟩ := Option.map_eq_some_iff.1 (h5.trans h4)
  exact Finset.mem_image.2 ⟨I, mem_met.2 ⟨i, hi, hI⟩, e⟩

/-! ## Measurability of the classes -/

/-- the leaves with given vertices -/
def Lab (m : ℕ) (a : ℕ → ℝ) (I₀ : Option (R.Isl o)) (h' : Fin m → Option (R.Isl o)) :
    Set (Z.L × Fin (R.mdeg o)) :=
  {ℓ |
    ℓ.1 ∈ (𝐁).Long m a ∧
      vv T H hRU hV hpos ℓ 0 = I₀ ∧
        ∀ j : Fin m, vv T H hRU hV hpos ℓ (hit (vv T H hRU hV hpos ℓ) (j + 1)) = h' j}

include hmp in
lemma lab_meas (I₀ : Option (R.Isl o)) (h' : Fin m → Option (R.Isl o)) :
    MeasurableSet (Lab T H hRU hV hF hpos Tu hN hw h1 hv m a I₀ h') :=
  by
  have := (𝐘).fin
  have hV' := vv_meas T H hRU hV hmp hpos
  have hL : MeasurableSet {ℓ : Z.L × Fin (R.mdeg o) | ℓ.1 ∈ (𝐁).Long m a} :=
    (long_meas T H hV hF Tu hN hw h1 hv m a).preimage measurable_fst
  have e :
    Lab T H hRU hV hF hpos Tu hN hw h1 hv m a I₀ h' =
      ({ℓ | ℓ.1 ∈ (𝐁).Long m a} ∩ {ℓ | 0 ≤ Z.N ℓ.1 ∧ vv T H hRU hV hpos ℓ 0 = I₀}) ∩
        ⋂ j : Fin m,
          ({ℓ | ℓ.1 ∈ (𝐁).Long m a}ᶜ ∪
            {ℓ |
              ℓ ∈ {ℓ : Z.L × Fin (R.mdeg o) | ℓ.1 ∈ (𝐁).Long m a} ∧
                vv T H hRU hV hpos ℓ (hit (vv T H hRU hV hpos ℓ) (j + 1)) = h' j}) :=
    by
    ext ℓ; simp only [mem_inter_iff, mem_iInter]; constructor
    · rintro ⟨h3, h4, h5⟩; exact ⟨⟨h3, Nat.zero_le _, h4⟩, fun j => .inr ⟨h3, h5 j⟩⟩
    · rintro ⟨⟨h3, -, h4⟩, h5⟩;
      exact ⟨h3, h4, fun j => ((h5 j).resolve_left fun h => h h3).2⟩
  rw [e]
  exact
    (hL.inter (hV' 0 I₀)).inter
      (MeasurableSet.iInter fun j =>
        hL.compl.union
          (meas_at_hit hV' hL
            (fun ℓ hℓ => long_hits T H hRU hV hF hpos Tu hN hw h1 hv hℓ (by omega)) _))

include hmp in
/-- `meas_label` -/
theorem meas_label (hR : RectFact) (I₀ : Option (R.Isl o)) (h' : Fin m → Option (R.Isl o))
    (c c' : Fin m → Set (Z.L × Fin (R.mdeg o))) :
    MeasurableSet
      {ℓ : Z.L × Fin (R.mdeg o) |
        ℓ.1 ∈ (𝐁).Long m a ∧
          vv T H hRU hV hpos ℓ 0 = I₀ ∧
            ∀ j : Fin m,
              vv T H hRU hV hpos ℓ (hit (vv T H hRU hV hpos ℓ) (j + 1)) = h' j ∧
                (𝐒).pcls (𝐘).rim (j + 1) ℓ = c j ∧ (𝐒).lcls (𝐘).rim (j + 1) ℓ = c' j} :=
  by
  have hM := lab_meas T H hRU hV hF hmp hpos Tu hN hw h1 hv (a := a) I₀ h'
  have := Fol.sbl Z.L (R.mdeg o) Z.meas_L
  have e :
    {ℓ : Z.L × Fin (R.mdeg o) |
        ℓ.1 ∈ (𝐁).Long m a ∧
          vv T H hRU hV hpos ℓ 0 = I₀ ∧
            ∀ j : Fin m,
              vv T H hRU hV hpos ℓ (hit (vv T H hRU hV hpos ℓ) (j + 1)) = h' j ∧
                (𝐒).pcls (𝐘).rim (j + 1) ℓ = c j ∧ (𝐒).lcls (𝐘).rim (j + 1) ℓ = c' j} =
      {ℓ |
        ℓ ∈ Lab T H hRU hV hF hpos Tu hN hw h1 hv m a I₀ h' ∧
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
  have hst :
    ∀ (ℓ : Z.L × Fin (R.mdeg o)) (I : R.Isl o), (𝐒).Hits ℓ 1 → (𝐒).st ℓ ∉ (𝐘).arch.intr I :=
    fun ℓ I h3 =>
    by
    obtain ⟨h4, h5, h6⟩ := hit_seg T H hRU hV hpos ℓ le_rfl h3
    have h7 :=
      seg_S0 T H hRU hV hpos ℓ (h6 0 h4)
        ⟨le_rfl, (Z.c_lt_d ℓ.1 ℓ.1.property 0 (Z.N_pos ℓ.1 ℓ.1.property)).le⟩
    exact ((𝐘).arch.mem_S.1 h7).2 I (by simp)
  refine
    Sys.meas_cls hR (planeCov_GS R o) (coord_measurable T H hRU hV hmp hpos)
      (fun I κ => (st_meas T H hRU hV hmp hpos) ((((𝐘).rim.ring I κ).closed).measurableSet))
      hst hm hM (fun ℓ hℓ => long_hits T H hRU hV hF hpos Tu hN hw h1 hv hℓ.1 le_rfl)
      (fun ℓ hℓ ℓ' hℓ' j hj hjm => ?_) c c'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact (hℓ.2.2 ⟨j, hjm⟩).trans (hℓ'.2.2 ⟨j, hjm⟩).symm

include hmp in
/-- `meas_term` -/
theorem meas_term {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    MeasurableSet
      {z : (Z.L × Fin (R.mdeg o)) × ℝ |
        z.1.1 ∈ (𝐁).Long m a ∧
          z.2 ∈ (𝐁).piece z.1.1 (hit (vv T H hRU hV hpos z.1) k - 1)} :=
  by
  have := (𝐘).fin
  have hV' := vv_meas T H hRU hV hmp hpos
  have hL : MeasurableSet {ℓ : Z.L × Fin (R.mdeg o) | ℓ.1 ∈ (𝐁).Long m a} :=
    (long_meas T H hV hF Tu hN hw h1 hv m a).preimage measurable_fst
  have e :
    {z : (Z.L × Fin (R.mdeg o)) × ℝ |
        z.1.1 ∈ (𝐁).Long m a ∧ z.2 ∈ (𝐁).piece z.1.1 (hit (vv T H hRU hV hpos z.1) k - 1)} =
      ⋃ i,
        (Prod.fst ⁻¹'
            {ℓ |
              ℓ ∈ {ℓ : Z.L × Fin (R.mdeg o) | ℓ.1 ∈ (𝐁).Long m a} ∧
                hit (vv T H hRU hV hpos ℓ) k = i + 1 ∧
                  vv T H hRU hV hpos ℓ (i + 1) ∈ (univ : Set (Option (R.Isl o)))}) ∩
          ({z | i < Z.N z.1.1} ∩
            {z |
              (if i < Z.N z.1.1 then Z.c z.1.1 i else 0) < z.2 ∧
                z.2 < if i < Z.N z.1.1 then Z.d z.1.1 i else 0}) :=
    by
    ext ⟨ℓ, y⟩; simp only [mem_iUnion]; constructor
    · rintro ⟨h3, h4⟩
      have h5 := long_hits T H hRU hV hF hpos Tu hN hw h1 hv h3 hkm
      obtain ⟨h6, h7, -⟩ := hit_seg T H hRU hV hpos ℓ hk h5
      refine
        ⟨hit (vv T H hRU hV hpos ℓ) k - 1,
          ⟨h3, by change hit (vv T H hRU hV hpos ℓ) k = _; omega, mem_univ _⟩, ?_⟩
      have h8 : hit (vv T H hRU hV hpos ℓ) k - 1 < Z.N ℓ.1 := by omega
      change y ∈ (if hit (vv T H hRU hV hpos ℓ) k - 1 < Z.N ℓ.1 then Ioo _ _ else ∅) at h4
      rw [ite_eq_left h8] at h4
      refine ⟨h8, ?_⟩
      change
        (if hit (vv T H hRU hV hpos ℓ) k - 1 < Z.N ℓ.1 then _ else (0 : ℝ)) < y ∧
          y < if hit (vv T H hRU hV hpos ℓ) k - 1 < Z.N ℓ.1 then _ else 0
      rw [ite_eq_left h8, ite_eq_left h8]; exact h4
    · rintro ⟨i, ⟨h3, h4, -⟩, h5, h6⟩
      replace h4 : hit (vv T H hRU hV hpos ℓ) k = i + 1 := h4
      replace h5 : i < Z.N ℓ.1 := h5
      change
        (if i < Z.N ℓ.1 then Z.c ℓ.1 i else (0 : ℝ)) < y ∧
          y < (if i < Z.N ℓ.1 then Z.d ℓ.1 i else 0) at h6
      rw [ite_eq_left h5, ite_eq_left h5] at h6
      refine ⟨h3, ?_⟩
      change y ∈ (if hit (vv T H hRU hV hpos ℓ) k - 1 < Z.N ℓ.1 then Ioo _ _ else ∅)
      rw [h4, Nat.add_sub_cancel, ite_eq_left h5]; exact h6
  rw [e]
  refine
    MeasurableSet.iUnion fun i =>
      (measurable_fst
            (meas_hit hV' hL
              (fun ℓ hℓ => long_hits T H hRU hV hF hpos Tu hN hw h1 hv hℓ hkm) _ _)).inter
        (((N_lt_meas T H Z i).preimage
              (by fun_prop : Measurable fun z : (Z.L × Fin (R.mdeg o)) × ℝ => z.1.1)).inter
          ?_)
  exact
    (measurableSet_lt
          ((c_meas T H Z i).comp
            (by fun_prop : Measurable fun z : (Z.L × Fin (R.mdeg o)) × ℝ => z.1.1))
          measurable_snd).inter
      (measurableSet_lt measurable_snd
        ((d_meas T H Z i).comp
          (by fun_prop : Measurable fun z : (Z.L × Fin (R.mdeg o)) × ℝ => z.1.1)))

end MLC.Ct
