/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverP
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimJ

/-! ## 32. Measurability of walks -/

@[expose] public section

open Set Filter Topology Function MeasureTheory
open scoped ENNReal Finset

noncomputable section
namespace MLC.SCov
open Funnel (S isOpen_S S_mono)
open Surf
open Walks (vis met hit mem_met met_mono hit_le hit_new hit_pos lt_of_lt_hit le_card_hit)

section Walk
variable {Λ W : Type} [MeasurableSpace Λ] [Countable W] {N : Λ → ℕ} {V : Λ → ℕ → Option W}

lemma upTo (hV : ∀ i o, MeasurableSet {ℓ | i ≤ N ℓ ∧ V ℓ i = o}) (n : ℕ)
    {Φ : (ℕ → Option W) → Prop}
    (hΦ : ∀ v v' : ℕ → Option W, (∀ i ≤ n, v i = v' i) → Φ v → Φ v') :
    MeasurableSet {ℓ | n ≤ N ℓ ∧ Φ (V ℓ)} :=
  by
  let ext : (Fin (n + 1) → Option W) → ℕ → Option W := fun f i =>
    if h : i < n + 1 then f ⟨i, h⟩ else none
  have e :
    {ℓ | n ≤ N ℓ ∧ Φ (V ℓ)} =
      ⋃ f : { f : Fin (n + 1) → Option W // Φ (ext f) },
        ⋂ i : Fin (n + 1), {ℓ | n ≤ N ℓ} ∩ {ℓ | (i : ℕ) ≤ N ℓ ∧ V ℓ i = f.val i} :=
    by
    ext ℓ; simp only [mem_iUnion, mem_iInter]; constructor
    · rintro ⟨h1, h2⟩
      refine
        ⟨⟨fun i => V ℓ i, hΦ _ _ (fun i hi => ?_) h2⟩, fun i =>
          ⟨h1, by have := i.isLt; omega, rfl⟩⟩
      simp only [ext, show i < n + 1 by omega, dite_true]
    · rintro ⟨⟨f, hf⟩, h⟩
      refine ⟨(h 0).1, hΦ _ _ (fun i hi => ?_) hf⟩
      simp only [ext, show i < n + 1 by omega, dite_true]
      exact ((h ⟨i, by omega⟩).2.2).symm
  have h0 : MeasurableSet {ℓ | n ≤ N ℓ} :=
    by
    have : {ℓ | n ≤ N ℓ} = ⋃ o, {ℓ | n ≤ N ℓ ∧ V ℓ n = o} := by ext ℓ; simp
    rw [this]; exact MeasurableSet.iUnion fun o => hV n o
  rw [e]
  exact MeasurableSet.iUnion fun f => MeasurableSet.iInter fun i => h0.inter (hV i _)

omit [Countable W] in
lemma met_congr {v v' : ℕ → Option W} {n : ℕ} (h : ∀ i ≤ n, v i = v' i) :
    met v n = met v' n := by
  ext x; rw [mem_met, mem_met]
  exact
    ⟨fun ⟨k, hk, e⟩ => ⟨k, hk, (h k hk).symm.trans e⟩, fun ⟨k, hk, e⟩ =>
      ⟨k, hk, (h k hk).trans e⟩⟩

omit [Countable W] in
lemma hit_eq_iff {v : ℕ → Option W} {j n : ℕ} (h : ∃ k, j + 1 ≤ #(met v k)) :
    hit v j = n ↔ j + 1 ≤ #(met v n) ∧ ∀ k < n, #(met v k) ≤ j :=
  by
  constructor
  · rintro rfl; exact ⟨le_card_hit h, fun k hk => lt_of_lt_hit hk⟩
  · rintro ⟨h1, h2⟩
    refine le_antisymm (hit_le h1) (le_of_not_gt fun h3 => ?_)
    have := h2 _ h3; have := le_card_hit h; omega

lemma meas_hit (hV : ∀ i o, MeasurableSet {ℓ | i ≤ N ℓ ∧ V ℓ i = o}) {M : Set Λ}
    (hM : MeasurableSet M) {j : ℕ} (hh : ∀ ℓ ∈ M, ∃ k ≤ N ℓ, j + 1 ≤ #(met (V ℓ) k)) (n : ℕ)
    (O : Set (Option W)) : MeasurableSet {ℓ | ℓ ∈ M ∧ hit (V ℓ) j = n ∧ V ℓ n ∈ O} :=
  by
  have h1 :=
    hM.inter
      (upTo hV n (Φ := fun v => (j + 1 ≤ #(met v n) ∧ ∀ k < n, #(met v k) ≤ j) ∧ v n ∈ O)
        fun v v' h => by
        rw [met_congr h, h n le_rfl]
        rintro ⟨⟨h1, h2⟩, h3⟩
        exact
          ⟨⟨h1, fun k hk => by rw [← met_congr fun i hi => h i (by omega)]; exact h2 k hk⟩,
            h3⟩)
  convert h1 using 1
  ext ℓ; constructor
  · rintro ⟨h2, h3, h4⟩
    obtain ⟨k, hk, h5⟩ := hh ℓ h2
    exact ⟨h2, h3 ▸ (hit_le h5).trans hk, (hit_eq_iff ⟨k, h5⟩).1 h3, h4⟩
  · rintro ⟨h2, h3, h4, h5⟩
    obtain ⟨k, hk, h6⟩ := hh ℓ h2
    exact ⟨h2, (hit_eq_iff ⟨k, h6⟩).2 h4, h5⟩

lemma meas_at_hit (hV : ∀ i o, MeasurableSet {ℓ | i ≤ N ℓ ∧ V ℓ i = o}) {M : Set Λ}
    (hM : MeasurableSet M) {j : ℕ} (hh : ∀ ℓ ∈ M, ∃ k ≤ N ℓ, j + 1 ≤ #(met (V ℓ) k))
    (o : Option W) : MeasurableSet {ℓ | ℓ ∈ M ∧ V ℓ (hit (V ℓ) j) = o} :=
  by
  have :
    {ℓ | ℓ ∈ M ∧ V ℓ (hit (V ℓ) j) = o} =
      ⋃ n, {ℓ | ℓ ∈ M ∧ hit (V ℓ) j = n ∧ V ℓ n ∈ ({ o } : Set _)} :=
    by
    ext ℓ; simp only [mem_iUnion]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, h1, rfl, h2⟩
    · rintro ⟨n, h1, rfl, h2⟩; exact ⟨h1, h2⟩
  rw [this]; exact MeasurableSet.iUnion fun n => meas_hit hV hM hh n _
end Walk

/-- **Lusin–Souslin**: the position on the circles is measurable. -/
theorem coord_meas {X Isl Λ : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] {A : Arch X Isl} [MeasurableSpace Λ] (Z : Sys A Λ) (B : Rim A)
    [Finite Isl] (hf : ∀ I, Finite (B.Cir I)) (hs : Measurable Z.st) :
    Measurable (Z.coord B) := by
  classical
  intro A hA
  let C : (Σ I, B.Cir I) → Set ℝ → Set Λ := fun k A =>
    {ℓ | Z.st ℓ ∈ (B.ring k.1 k.2).c '' (A ∩ Ico 0 1)}
  have hC : ∀ k, ∀ A, MeasurableSet A → MeasurableSet (C k A) := fun k A hA =>
    hs
      ((hA.inter measurableSet_Ico).image_of_continuousOn_injOn
        (B.ring k.1 k.2).c_cont.continuousOn fun s hs s' hs' e =>
        by
        obtain ⟨m, hm⟩ := (B.ring k.1 k.2).c_inj e
        have h1 := hs.2; have h2 := hs'.2
        have h3 : (m : ℝ) < 1 := by linarith [h1.1, h2.2]
        have h4 : (-1 : ℝ) < m := by linarith [h1.2, h2.1]
        have h5 : m < 1 := by exact_mod_cast h3
        have h6 : -1 < m := by exact_mod_cast h4
        obtain rfl : m = 0 := by omega
        simpa using hm.symm)
  have e : Z.coord B ⁻¹' A = (⋃ k, C k A) ∪ ((⋃ k, C k univ)ᶜ ∩ {ℓ | (0 : ℝ) ∈ A}) :=
    by
    ext ℓ; constructor
    · intro h
      by_cases h1 :
        ∃ s ∈ Ico (0 : ℝ) 1, ∃ I, ∃ κ : B.Cir I, Z.γ ℓ (Z.c ℓ 0) = (B.ring I κ).c s
      · obtain ⟨s, hs, I, κ, h2⟩ := h1
        rw [mem_preimage, Z.coord_eq B hs h2] at h
        exact .inl (mem_iUnion.2 ⟨⟨I, κ⟩, s, ⟨h, hs⟩, h2.symm⟩)
      · refine .inr ⟨fun h2 => ?_, ?_⟩
        · obtain ⟨⟨I, κ⟩, s, ⟨-, hs⟩, h3⟩ := mem_iUnion.1 h2;
          exact h1 ⟨s, hs, I, κ, h3.symm⟩
        · rw [mem_preimage, Sys.coord, dite_eq_right h1] at h; exact h
    · rintro (h | ⟨h1, h2⟩)
      · obtain ⟨⟨I, κ⟩, s, ⟨h, hs⟩, h3⟩ := mem_iUnion.1 h
        rw [mem_preimage, Z.coord_eq B hs h3.symm]; exact h
      · rw [mem_preimage, Sys.coord, dite_eq_right]
        · exact h2
        · rintro ⟨s, hs, I, κ, h3⟩;
          exact h1 (mem_iUnion.2 ⟨⟨I, κ⟩, s, ⟨mem_univ _, hs⟩, h3.symm⟩)
  rw [e]
  exact
    (MeasurableSet.iUnion fun k => hC k A hA).union
      ((MeasurableSet.iUnion fun k => hC k _ .univ).compl.inter (MeasurableSet.const _))

/-! ## 33. The deck group -/

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : Frame F x₀ K n} (o : R.Sheet) {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : (n : ZMod p) = 0}
  {E : D.Quads h P} {t₀ η t : ℝ} (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
  (hRU : ∀ i, R.W i ⊆ U) (Z : SegData R hn E t₀ η t)

attribute [local instance] Frame.instMulActionSg Frame.instMulActionIsl
local notation "𝐘" => geo o hn T H hRU
local notation "𝐍" => mid o hn T H hRU (SegData.toCovers Z)

/-- **Deck transformations are symmetries of the surface with its islands.** -/
theorem act : Act (𝐘).arch R.Mon
    where
  cont := R.cont_smul o
  sym σ h
    h' := by
    refine (𝐘).sym (fun x => R.GS_smul o σ x) (fun I x => ?_) fun I => rfl
    change
      (σ : Equiv.Perm R.Sheet) • x.val ∈
          (fun f : R.Fam => (σ : Equiv.Perm R.Sheet) • f) '' I.val.2 ↔
        x.val ∈ I.val.2
    exact (MulAction.injective (σ : Equiv.Perm R.Sheet)).mem_set_image

/-! ## 34. Measurability of the walks of the lifted leaves -/

include T H in
lemma N_lt_meas (i : ℕ) : MeasurableSet {ℓ : Z.L | i < Z.N ℓ} := by
  convert measurable_subtypeVal (Z.meas_N T H i) using 1
  ext ℓ; exact ⟨fun h => ⟨ℓ.property, h⟩, fun h => h.2⟩

include T H in
lemma cls_meas (i : ℕ) (A : Set (R.Disk × Option (Set ℂ))) :
    MeasurableSet {ℓ : Z.L | i < Z.N ℓ ∧ Z.cls ℓ i ∈ A} :=
  by
  convert measurable_subtypeVal (Z.meas_cls T H i A) using 1
  ext ℓ; exact ⟨fun h => ⟨ℓ.property, h⟩, fun h => h.2⟩

include T H in
lemma c_meas (i : ℕ) : Measurable fun ℓ : Z.L => if i < Z.N ℓ then Z.c ℓ i else 0 := by
  refine measurable_of_Iio fun w => ?_
  have h1 : MeasurableSet {ℓ : Z.L | i < Z.N ℓ ∧ Z.c ℓ i < w} := by
    convert measurable_subtypeVal (Z.meas_c T H i w) using 1
    ext ℓ; exact ⟨fun h => ⟨ℓ.property, h⟩, fun h => h.2⟩
  convert h1.union ((N_lt_meas T H Z i).compl.inter (MeasurableSet.const ((0 : ℝ) < w))) using 1
  ext ℓ
  by_cases h : i < Z.N ℓ <;> simp [h]

include T H in
lemma d_meas (i : ℕ) : Measurable fun ℓ : Z.L => if i < Z.N ℓ then Z.d ℓ i else 0 := by
  refine measurable_of_Ioi fun w => ?_
  have h1 : MeasurableSet {ℓ : Z.L | i < Z.N ℓ ∧ w < Z.d ℓ i} := by
    convert measurable_subtypeVal (Z.meas_d T H i w) using 1
    ext ℓ; exact ⟨fun h => ⟨ℓ.property, h⟩, fun h => h.2⟩
  convert h1.union ((N_lt_meas T H Z i).compl.inter (MeasurableSet.const (w < (0 : ℝ)))) using 1
  ext ℓ
  by_cases h : i < Z.N ℓ <;> simp [h]

variable {pos : Fin (R.deg o) × (Z.L × ℝ) → R.Sg o} (hmp : Measurable pos)
  (hpos : ∀ ℓ, IsLifts o Z ℓ fun i y => pos (i, ℓ, y))

include hmp in
lemma at_meas {f : Z.L → ℝ} (hf : Measurable f) :
    Measurable fun ℓ : Z.L × Fin (R.deg o) => gm o Z pos ℓ (f ℓ.1) :=
  hmp.comp (by fun_prop)

include T H hmp in
lemma atc_meas (i : ℕ) {A : Set (R.Sg o)} (hA : MeasurableSet A) :
    MeasurableSet {ℓ : Z.L × Fin (R.deg o) | i < Z.N ℓ.1 ∧ gm o Z pos ℓ (Z.c ℓ.1 i) ∈ A} :=
  by
  convert
    ((N_lt_meas T H Z i).preimage measurable_fst).inter
      (at_meas o Z hmp (c_meas T H Z i) hA) using
    1
  ext ℓ; refine and_congr_right fun h => ?_
  rw [mem_preimage, ite_eq_left (show i < Z.N ℓ.1 from h)]

include T H hmp in
lemma atd_meas (i : ℕ) {A : Set (R.Sg o)} (hA : MeasurableSet A) :
    MeasurableSet {ℓ : Z.L × Fin (R.deg o) | i < Z.N ℓ.1 ∧ gm o Z pos ℓ (Z.d ℓ.1 i) ∈ A} :=
  by
  convert
    ((N_lt_meas T H Z i).preimage measurable_fst).inter
      (at_meas o Z hmp (d_meas T H Z i) hA) using
    1
  ext ℓ; refine and_congr_right fun h => ?_
  rw [mem_preimage, ite_eq_left (show i < Z.N ℓ.1 from h)]

include hmp in
/-- the walks upstairs are measurable -/
lemma vv_meas (i : ℕ) (q : Option (R.Isl o)) :
    MeasurableSet {ℓ : Z.L × Fin (R.deg o) | i ≤ Z.N ℓ.1 ∧ vv T H hRU hpos ℓ i = q} :=
  by
  have hI : ∀ I, MeasurableSet ((𝐘).arch.isle I) := fun I =>
    ((𝐘).arch.closed I).measurableSet
  cases i with
  |
    zero =>
    have h1 :
      ∀ ℓ : Z.L × Fin (R.deg o),
        ∀ I, vv T H hRU hpos ℓ 0 = some I ↔ gm o Z pos ℓ (Z.c ℓ.1 0) ∈ (𝐘).arch.isle I :=
      fun ℓ I => by
      have h0 := Z.N_pos ℓ.1 ℓ.1.property
      obtain ⟨J, -, hJ⟩ := exists_src T H hRU hpos ℓ h0
      have h2 : vv T H hRU hpos ℓ 0 = some J :=
        congrArg some (useg_src T H hRU hpos ℓ h0 hJ)
      rw [h2]
      exact
        ⟨fun e => Option.some.inj e ▸ hJ, fun h => congrArg some ((𝐘).arch.disj _ _ _ hJ h)⟩
    rcases q with _ | I
    · convert MeasurableSet.empty using 1
      ext ℓ; simp [vv, vis]
    · convert atc_meas o T H Z hmp 0 (hI I) using 1
      ext ℓ; rw [mem_ofPred_eq, h1];
      exact ⟨fun h => ⟨Z.N_pos ℓ.1 ℓ.1.property, h.2⟩, fun h => ⟨Nat.zero_le _, h.2⟩⟩
  | succ
    i =>
    have h0 :
      ∀ ℓ : Z.L × Fin (R.deg o),
        i < Z.N ℓ.1 → ((Z.cls ℓ.1 i).2 = none ↔ Z.tgt ℓ.1 i = none) :=
      fun ℓ hi => by change (Z.tgt ℓ.1 i).map _ = none ↔ _; simp
    rcases q with _ | I
    · convert
        (cls_meas T H Z i {s | s.2 = none}).preimage
          (measurable_fst (β := Fin (R.deg o))) using
        1
      ext ℓ; refine and_congr_right fun h => ?_
      rw [mem_ofPred_eq, h0 ℓ h]
      constructor
      · intro e
        by_contra h1
        have h1' := Option.isSome_iff_ne_none.2 h1
        obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h1'
        obtain ⟨J, -, hJ⟩ := exists_tgt T H hRU hpos ℓ h hW
        have := useg_tgt T H hRU hpos ℓ h h1' hJ
        rw [show (useg T H hRU hpos ℓ i).tgt = none from e] at this; cases this
      · intro e; exact useg_tgt_none T H hRU hpos ℓ e
    · convert
        ((cls_meas T H Z i {s | s.2 = none}ᶜ).preimage
              (measurable_fst (β := Fin (R.deg o)))).inter
          (atd_meas o T H Z hmp i (hI I)) using
        1
      ext ℓ; constructor
      · rintro ⟨h, e⟩
        have h1 : Z.tgt ℓ.1 i ≠ none := fun h2 =>
          by
          have := useg_tgt_none T H hRU hpos ℓ h2
          rw [show (useg T H hRU hpos ℓ i).tgt = some I from e] at this; cases this
        have h1' := Option.isSome_iff_ne_none.2 h1
        obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 h1'
        obtain ⟨J, -, hJ⟩ := exists_tgt T H hRU hpos ℓ h hW
        have h2 := useg_tgt T H hRU hpos ℓ h h1' hJ
        rw [show (useg T H hRU hpos ℓ i).tgt = some I from e] at h2
        obtain rfl := Option.some.inj h2
        exact ⟨⟨h, fun h3 => h1 ((h0 ℓ h).1 h3)⟩, h, hJ⟩
      · rintro ⟨⟨h, h1⟩, -, hJ⟩
        exact
          ⟨h,
            useg_tgt T H hRU hpos ℓ h
              (Option.isSome_iff_ne_none.2 fun h2 => h1 ((h0 ℓ h).2 h2)) hJ⟩

end MLC.SCov
