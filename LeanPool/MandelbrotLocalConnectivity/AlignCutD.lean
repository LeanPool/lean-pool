/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Data.List.Intervals
public import LeanPool.MandelbrotLocalConnectivity.AlignCutC
public import LeanPool.MandelbrotLocalConnectivity.AlignCutB

/-!
# The runs at time `s` as chains of the runs at time `t ≥ s`

Surface side of the fields `cut` and `whole` ([Jas26a, Section 3.3 and the first half of the proof
of Lemma 4.1]).
* `fam`, `thin`: the thin disks `Od` around the components of `A_t`, as a family for
  `AlignCut.Two`. A disk is new if it is not a disk of time `s`.
* `run_wr`, `leaf_free`: a run is a path in three parts, whose middle part avoids the holes of
  time `s`.
* `chain`: the run of the segments `i, …, J` is the chain of the runs at time `t` whose first
  segment is one of them.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.AlignCut
open AlignM (i0 i1 io)
open Surf
open Funnel (S isOpen_S S_mono)
open AlignActual (Hole Ct fin zend run runs rend nruns)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}
variable (T : Strips R U h P) {hn : (n : ZMod p) = 0} {t₀ η τ : ℝ} (H : Fine R hn U h P t₀ η τ)

/-! ## The disks -/

omit [NeZero p] in
lemma tn_mono (R : Frame F x₀ K n) {s t : ℕ} (hs : s ≤ t) : Tn F K s ⊆ Tn F K t := fun z hz => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hz : F^[s] z ∈ ⋃ i, K i)
  have h1 : F^[t - s] (F^[s] z) ∈ ⋃ i, K i := R.cyc.sub_Tn (t - s) j hj
  rw [← iterate_add_apply, Nat.sub_add_cancel hs] at h1; exact h1

omit [NeZero p] in
/-- the hole in a disk of time `m` belongs to `A_m` -/
lemma hole_sub {m : ℕ} (hm : m ≤ n) {Y : R.Disk} (hY : Y ∈ Ct R m) :
    Y.val.2 ∩ Tn F K n ⊆ Tn F K m := fun z hz => by
  rw [← Hole_Ct R hm]
  exact ⟨hz.2, mem_iUnion₂.2 ⟨Y, hY, hz.1⟩⟩

omit [NeZero p] in
/-- a point of a disk that lies in a hole is over the `K` of the disk -/
lemma over_K {Y : R.Disk} {z : ℂ} (h1 : z ∈ Y.val.2) (h2 : z ∈ Tn F K n) : F^[n] z ∈ K Y.val.1 := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h2 : F^[n] z ∈ ⋃ i, K i)
  by_cases h : j = Y.val.1
  · exact h ▸ hj
  · exact (disjoint_left.1 (R.nbds.disj _ _ h) (R.nbds.sub _ hj) (disk_over Y h1)).elim

omit [NeZero p] in
lemma hole_Od {Y : R.Disk} {z : ℂ} (h1 : z ∈ Y.val.2) (h2 : z ∈ Tn F K n) {r : ℝ} :
    z ∈ Od R P r Y :=
  ⟨h1, Or.inl (over_K h1 h2)⟩

omit [NeZero p] in
lemma Od_inter {m : ℕ} (hm : m ≤ n) {Y : R.Disk} (hY : Y ∈ Ct R m) {r : ℝ} :
    Od R P r Y ∩ Tn F K m = Y.val.2 ∩ Tn F K n :=
  Subset.antisymm (fun _ hz => ⟨hz.1.1, tn_mono R hm hz.2⟩) fun _ hz =>
    ⟨hole_Od hz.1 hz.2, hole_sub hm hY hz⟩

omit [NeZero p] in
lemma exists_disk {z : ℂ} (hz : z ∈ Tn F K n) : ∃ Y : R.Disk, z ∈ Y.val.2 :=
  by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hz : F^[n] z ∈ ⋃ i, K i)
  exact
    ⟨R.disk i z (R.nbds.sub i hi),
      mem_connectedComponentIn (F := F^[n] ⁻¹' R.W i) (R.nbds.sub i hi)⟩

omit [NeZero p] in
lemma new_iff {m : ℕ} (hm : m ≤ n) (Y : R.Disk) {r : ℝ} :
    Disjoint (Od R P r Y) (Tn F K m) ↔ Y ∉ Ct R m :=
  by
  constructor
  · rintro h1 ⟨y, hy, hy'⟩
    exact disjoint_left.1 h1 (hole_Od hy (tn_mono R hm hy')) hy'
  · exact fun h1 => disjoint_left.2 fun y hy hy' => h1 ⟨y, hy.1, hy'⟩

include T H

omit [NeZero p] in
theorem fam (hDC : Pseudo.DiskChart) {s t : ℕ} (hs : s ≤ t) (ht : t ≤ n) :
    Fam (F^[n] ⁻¹' U) (Tn F K s) (Tn F K t) (Od R P (2 * τ))
    where
  cell := Od_cell T H hDC
  disj Y Y' hY := disjoint_left.2 fun z hz hz' => hY (disk_unique hz.1 hz'.1)
  sub := Od_U H
  cov z
    hz := by
    classical
    obtain ⟨Y, hY⟩ := exists_disk (R := R) (tn_mono R ht hz)
    exact mem_iUnion.2 ⟨Y, hole_Od hY (tn_mono R ht hz)⟩
  mono := tn_mono R hs
  dich
    Y := by
    by_cases hY : Y ∈ Ct R s
    · exact Or.inr fun z hz => hole_sub (hs.trans ht) hY ⟨hz.1.1, tn_mono R ht hz.2⟩
    · exact Or.inl ((new_iff (hs.trans ht) Y).2 hY)

open scoped Classical in
omit [NeZero p] in
theorem thin (hDC : Pseudo.DiskChart) (C : Covers R h P t₀) {t : ℕ} (ht : t ≤ n) :
    Thin (Tn F K t) (Od R P (2 * τ)) := fun Y O hO hE =>
  by
  by_cases hY : Y ∈ Ct R t
  · rw [Od_inter ht hY] at hE ⊢
    obtain ⟨ε, e1, e2⟩ := Q_low T H C hO hE
    obtain ⟨t1, t2, t3⟩ := two_t H
    set ε' := min ε (2 * τ)
    have p1 : 0 < ε' := lt_min e1 t1
    have p2 : ε' ≤ t₀ := (min_le_right _ _).trans t2
    have hoV := ((T.nb hDC H.thin p1 p2).cell Y.val.1).isOpen
    have hoY : IsOpen Y.val.2 := disk_open Y
    refine
      ⟨O ∩ Od R P ε' Y, hO.inter (hoY.inter (hoV.preimage (R.dbl.cont.iterate n))),
        fun z hz => ⟨hE hz, hole_Od hz.1 hz.2⟩, inter_subset_left, fun z hz w hw => ?_⟩
    have lift : ∀ z ∈ (O ∩ Od R P ε' Y) \ Tn F K t, z ∈ C.Q Y '' S ε' := fun z hz => by
      rw [C.low Y ε' p1 p2]; exact ⟨hz.1.2, fun h => hz.2 (hole_sub ht hY ⟨hz.1.2.1, h⟩)⟩
    obtain ⟨ζ, hζ, rfl⟩ := lift z hz
    obtain ⟨ξ, hξ, rfl⟩ := lift w hw
    have hS' : S ε' ⊆ S (2 * τ) := S_mono (min_le_right _ _)
    have hQ : ContinuousOn (C.Q Y) (S ε') := (C.cont Y).mono (hS'.trans (S2_sub H _))
    have hJ : JoinedIn (S ε') ζ ξ :=
      ((Strips.convex_S ε').isPathConnected ⟨ζ, hζ⟩).joinedIn _ hζ _ hξ
    refine (hJ.map hQ).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact
      ⟨e2 x (hS' hx) (hx.2.trans_le (min_le_left _ _)), fun h =>
        (Q_free T C Y (S2_sub H _ (hS' hx))).2 (tn_mono R ht h)⟩
  · refine ⟨∅, isOpen_empty, fun z hz => ?_, empty_subset _, fun z hz => hz.1.elim⟩
    exact (disjoint_left.1 ((new_iff ht Y).2 hY) hz.1 hz.2).elim

/-! ## The runs -/

omit T H in
/-- the image under the annular cover of the vertical path over `x` -/
def vt (Q : ℂ → ℂ) (τ x u : ℝ) : ℂ := Q ((x : ℂ) + ((3 * u * τ : ℝ) : ℂ) * I)

omit T H in
lemma Leg.mono {Ω Ω' E E' : Set ℂ} {A : ℝ → ℂ} (h : Leg Ω E A) (h1 : Ω ⊆ Ω') (h2 : E ⊆ E') :
    Leg Ω' E' A :=
  ⟨h.cont, fun t ht => h1 (h.mem t ht), fun O hO hE => h.src O hO (h2.trans hE)⟩

omit [NeZero p] in
/-- the vertical paths run down to the hole, inside the thin disk -/
lemma vt_leg (C : Covers R h P t₀) (Y : R.Disk) (x : ℝ) :
    Leg (F^[n] ⁻¹' U \ Tn F K n) (Y.val.2 ∩ Tn F K n) (vt (C.Q Y) τ x) ∧
      ∀ u ∈ Ioc (0 : ℝ) (1 / 3), vt (C.Q Y) τ x u ∈ Od R P (2 * τ) Y :=
  by
  have hτ := H.pos
  have him : ∀ u : ℝ, ((x : ℂ) + ((3 * u * τ : ℝ) : ℂ) * I).im = 3 * u * τ := fun u => by
    simp
  have hS' : ∀ u ∈ Ioc (0 : ℝ) (1 / 3), (x : ℂ) + ((3 * u * τ : ℝ) : ℂ) * I ∈ S (2 * τ) :=
    fun u hu => ⟨by rw [him]; have := hu.1; positivity, by rw [him]; nlinarith [hu.2]⟩
  refine
    ⟨⟨((C.cont Y).mono (S2_sub H _)).comp (by fun_prop) hS', fun u hu =>
        Q_free T C Y (S2_sub H _ (hS' u hu)), fun O hO hE => ?_⟩,
      fun u hu => Q_mem_Od H C (hS' u hu)⟩
  obtain ⟨ε, e1, e2⟩ := Q_low T H C hO hE
  refine ⟨ε / (3 * τ), by positivity, fun u hu hd => e2 _ (hS' u hu) ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hd
  rw [him]; linarith

variable {E : D.Quads h P} (Z : SegData R hn E t₀ η τ)

omit T H in
lemma run_wr (ℓ : Fin D.m × ℝ) (i j : ℕ) :
    run Z ℓ i j =
      wr (vt (Z.Q (Z.src ℓ i)) τ (Z.lift ℓ i (Z.c ℓ i)).re) (fun y => lp D.qh (ℓ, y))
        (Z.c ℓ i) (Z.d ℓ j) (vt (Z.Q (fin Z ℓ j)) τ (zend Z ℓ j).re) :=
  rfl

variable {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L)
include hℓ

omit T H in
/-- the start of a segment, as a point of the annular cover -/
lemma vt_src {i : ℕ} (hi : i < Z.N ℓ) :
    vt (Z.Q (Z.src ℓ i)) τ (Z.lift ℓ i (Z.c ℓ i)).re (1 / 3) = lp D.qh (ℓ, Z.c ℓ i) :=
  by
  have l1 := Z.lift_start ℓ hℓ i hi
  have l2 := (Z.lift_on ℓ hℓ i hi).eq _ ((Z.J_sub ℓ hℓ i hi).1 ⟨le_rfl, Z.c_lt_d ℓ hℓ i hi⟩)
  rw [← l2]; unfold vt; congr 1
  apply Complex.ext <;> simp [l1]

lemma vt_tgt {j : ℕ} (hj : j < Z.N ℓ) {Y : R.Disk} (hY : Z.tgt ℓ j = some Y) :
    fin Z ℓ j = Y ∧ vt (Z.Q (fin Z ℓ j)) τ (zend Z ℓ j).re (1 / 3) = lp D.qh (ℓ, Z.d ℓ j) :=
  by
  obtain ⟨f1, f2, f3, f4⟩ := Z.zend_spec T H hℓ hj hY
  refine ⟨f1, ?_⟩
  rw [← f4, f1]; unfold vt; congr 1
  apply Complex.ext <;> simp [f3]

omit T H in
omit hℓ in
/-- a height of a run is in a segment or in a passage -/
lemma loc {i J : ℕ} (hiJ : i ≤ J) :
    J < Z.N ℓ →
      ∀ y ∈ Icc (Z.c ℓ i) (Z.d ℓ J),
        (∃ r, i ≤ r ∧ r ≤ J ∧ y ∈ Icc (Z.c ℓ r) (Z.d ℓ r)) ∨
          ∃ r, i ≤ r ∧ r < J ∧ y ∈ Icc (Z.d ℓ r) (Z.c ℓ (r + 1)) :=
  by
  induction J, hiJ using Nat.le_induction with
  | base => exact fun _ y hy => Or.inl ⟨i, le_rfl, le_rfl, hy⟩
  | succ J hiJ ih =>
    intro hJ y hy
    rcases le_total y (Z.d ℓ J) with h1 | h1
    · rcases ih (by omega) y ⟨hy.1, h1⟩ with ⟨r, a, b, c⟩ | ⟨r, a, b, c⟩
      exacts [Or.inl ⟨r, a, by omega, c⟩, Or.inr ⟨r, a, by omega, c⟩]
    · rcases le_total y (Z.c ℓ (J + 1)) with h2 | h2
      · exact Or.inr ⟨J, hiJ, by omega, h1, h2⟩
      · exact Or.inl ⟨J + 1, by omega, le_rfl, h2, hy.2⟩

omit T H in
lemma c_le_d {i J : ℕ} (hiJ : i ≤ J) : J < Z.N ℓ → Z.c ℓ i < Z.d ℓ J := by
  induction J, hiJ using Nat.le_induction with
  | base => exact fun h => Z.c_lt_d ℓ hℓ i h
  | succ J hiJ ih =>
    exact fun h => (ih (by omega)).trans ((Z.d_le_c ℓ hℓ J h).trans_lt (Z.c_lt_d ℓ hℓ _ h))

/--
**A run avoids the holes of the disks that are not cut**: it may pass through disks of a later
time only.
-/
theorem leaf_free {m : ℕ} (hm : m ≤ n) {i J : ℕ} (hiJ : i ≤ J) (hJ : J < Z.N ℓ)
    {Y₂ : R.Disk} (hY₂ : Z.tgt ℓ J = some Y₂)
    (hC : ∀ r, i ≤ r → r < J → Z.src ℓ (r + 1) ∉ Ct R m) :
    ∀ y ∈ Icc (Z.c ℓ i) (Z.d ℓ J), lp D.qh (ℓ, y) ∈ F^[n] ⁻¹' U \ Tn F K m :=
  by
  have hin : ∀ {Y : R.Disk} {z : ℂ}, z ∈ Y.val.2 → z ∈ Tn F K n → InDisk R P τ Y z :=
    fun h1 h2 => ⟨h1, Or.inl (over_K h1 h2)⟩
  have hsub : F^[n] ⁻¹' U \ Tn F K n ⊆ F^[n] ⁻¹' U \ Tn F K m :=
    sdiff_subset_sdiff_right (tn_mono R hm)
  have hdom : ∀ y, Z.c ℓ i ≤ y → y < Z.b ℓ → lp D.qh (ℓ, y) ∈ F^[n] ⁻¹' U := fun y h1 h2 =>
    (Z.trim ℓ hℓ).dom y
      ⟨(Z.trim ℓ hℓ).a_pos.trans_le ((Z.le_c ℓ hℓ i (by omega)).trans h1), h2⟩
  have hs : ∀ r < Z.N ℓ, lp D.qh (ℓ, Z.c ℓ r) ∈ F^[n] ⁻¹' U \ Tn F K n := fun r hr => by
    rw [← vt_src Z hℓ hr]; exact (vt_leg T H Z.toCovers _ _).1.mem _ third
  have he :
    ∀ r < Z.N ℓ, ∀ Y, Z.tgt ℓ r = some Y → lp D.qh (ℓ, Z.d ℓ r) ∈ F^[n] ⁻¹' U \ Tn F K n :=
    fun r hr Y hY => by
    rw [← (vt_tgt T H Z hℓ hr hY).2]
    exact (vt_leg T H Z.toCovers _ _).1.mem _ third
  intro y hy
  rcases loc Z hiJ hJ y hy with ⟨r, a1, a2, a3⟩ | ⟨r, a1, a2, a3⟩
  · have hr : r < Z.N ℓ := by omega
    rcases eq_or_lt_of_le a3.1 with h1 | h1
    · rw [← h1]; exact hsub (hs r hr)
    rcases eq_or_lt_of_le a3.2 with h2 | h2
    · rw [h2]
      rcases eq_or_lt_of_le a2 with h3 | h3
      · rw [h3]; exact hsub (he J hJ _ hY₂)
      · exact hsub (he r hr _ (Z.tgt_src ℓ hℓ r (by omega)))
    · refine ⟨hdom y hy.1 (h2.trans_le (Z.d_le ℓ hℓ r hr)), fun h3 => ?_⟩
      have h4 := tn_mono R hm h3
      obtain ⟨Y, hY⟩ := exists_disk (R := R) h4
      exact Z.free ℓ hℓ r hr y ⟨h1, h2⟩ Y (hin hY h4)
  · have hr : r + 1 < Z.N ℓ := by omega
    refine
      ⟨hdom y hy.1 ((a3.2.trans_lt (Z.c_lt_d ℓ hℓ _ hr)).trans_le (Z.d_le ℓ hℓ _ hr)),
        fun h3 => ?_⟩
    have h4 := tn_mono R hm h3
    obtain ⟨Y, hY⟩ := exists_disk (R := R) h4
    have h5 := Z.pass ℓ hℓ r hr y a3 Y (hin hY h4)
    exact hC r a1 a2 (h5 ▸ ⟨_, hY, h3⟩)

/-- a run is a path between the holes of its first and its last disk -/
theorem run_e {m : ℕ} (hm : m ≤ n) {i J : ℕ} (hiJ : i ≤ J) (hJ : J < Z.N ℓ) {Y₂ : R.Disk}
    (hY₂ : Z.tgt ℓ J = some Y₂) (hC : ∀ r, i ≤ r → r < J → Z.src ℓ (r + 1) ∉ Ct R m) :
    EHom (F^[n] ⁻¹' U \ Tn F K m) ((Z.src ℓ i).val.2 ∩ Tn F K n) (Y₂.val.2 ∩ Tn F K n)
      (run Z ℓ i J) (run Z ℓ i J) :=
  by
  have hsub : F^[n] ⁻¹' U \ Tn F K n ⊆ F^[n] ⁻¹' U \ Tn F K m :=
    sdiff_subset_sdiff_right (tn_mono R hm)
  obtain ⟨f1, f2⟩ := vt_tgt T H Z hℓ hJ hY₂
  have L2 := (vt_leg T H Z.toCovers (fin Z ℓ J) (zend Z ℓ J).re).1
  rw [run_wr]
  exact
    wr_path ((vt_leg T H Z.toCovers _ _).1.mono hsub subset_rfl) (L2.mono hsub (by rw [f1]))
      (c_le_d Z hℓ hiJ hJ).le
      ((Z.leaf_cont hℓ).mono
        (Icc_subset_Icc (Z.le_c ℓ hℓ i (by omega)) (Z.d_le ℓ hℓ J hJ)))
      (leaf_free T H Z hℓ hm hiJ hJ hY₂ hC) (vt_src Z hℓ (by omega)) f2

omit T H hℓ in
open scoped Classical in
/-- the runs for the cut disks `C` whose first segment is one of `i, …, J` -/
def pl (C : Set R.Disk) (ℓ : Fin D.m × ℝ) (i J : ℕ) : List (ℕ × ℕ) :=
  ((List.Ico i (J + 1)).filter fun i => Z.src ℓ i ∈ C).map fun i => (i, rend Z C ℓ i)

omit T H hℓ in
lemma pl_all (C : Set R.Disk) (ℓ : Fin D.m × ℝ) (hN : 0 < Z.N ℓ) :
    pl Z C ℓ 0 (Z.N ℓ - 1) = runs Z C ℓ := by
  classical
  unfold pl runs;
  rw [Nat.sub_add_cancel hN, List.Ico.zero_bot]

omit T H hℓ in
open scoped Classical in
lemma pl_sub (C : Set R.Disk) {i J : ℕ} (hJ : J < Z.N ℓ) :
    ∀ r ∈ pl Z C ℓ i J, r ∈ runs Z C ℓ := fun r hr =>
  by
  unfold pl at hr; unfold runs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
  exact
    List.mem_map.2
      ⟨j,
        List.mem_filter.2 ⟨List.mem_range.2 (by have := (List.Ico.mem.1 h1).2; omega), h2⟩,
        rfl⟩

omit T H hℓ in
open scoped Classical in
/-- the first run, and the others -/
lemma pl_cons (C : Set R.Disk) {i j J : ℕ} (hij : i ≤ j) (hjJ : j ≤ J) (hi : Z.src ℓ i ∈ C)
    (hC : ∀ r, i ≤ r → r < j → Z.src ℓ (r + 1) ∉ C) :
    pl Z C ℓ i J =
      (i, rend Z C ℓ i) ::
        ((List.Ico (j + 1) (J + 1)).filter fun i => Z.src ℓ i ∈ C).map fun i =>
          (i, rend Z C ℓ i) :=
  by
  have h1 : (List.Ico (i + 1) (j + 1)).filter (fun i => decide (Z.src ℓ i ∈ C)) = [] :=
    List.filter_eq_nil_iff.2 fun r hr =>
      by
      have := List.Ico.mem.1 hr
      have h2 := hC (r - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h2
      simpa using h2
  unfold pl
  rw [List.Ico.eq_cons (by omega), List.filter_cons_of_pos (by simpa using hi), ←
    List.Ico.append_consecutive (show i + 1 ≤ j + 1 by omega) (show j + 1 ≤ J + 1 by omega),
    List.filter_append, h1, List.nil_append, List.map_cons]

/--
**A run at time `s` is a chain of runs at time `t`** ([Jas26a, first half of the proof of Lemma
4.1]): `i, …, J` are consecutive segments, no disk between them is a disk of time `s`, and the
last one ends at a
disk of time `s`. -/
theorem chain (hDC : Pseudo.DiskChart) {s t : ℕ} (hs : s ≤ t) (ht : t ≤ n) {J : ℕ}
    (hJ : J < Z.N ℓ) {Y₂ : R.Disk} (hY₂ : Z.tgt ℓ J = some Y₂) (hY₂s : Y₂ ∈ Ct R s)
    (hlast : J + 1 = Z.N ℓ ∨ Z.src ℓ (J + 1) ∈ Ct R t) :
    ∀ (k i : ℕ),
      J - i = k →
        i ≤ J →
          Z.src ℓ i ∈ Ct R t →
            (∀ r, i ≤ r → r < J → Z.src ℓ (r + 1) ∉ Ct R s) →
              Ch (F^[n] ⁻¹' U) (Tn F K s) (Tn F K t) (Od R P (2 * τ))
                ((pl Z (Ct R t) ℓ i J).map fun r => run Z ℓ r.1 r.2) (Z.src ℓ i)
                (run Z ℓ i J) :=
  by
  classical
  have Φ := fam T H hDC hs ht
  have hst : Ct R s ⊆ Ct R t := fun Y ⟨y, h1, h2⟩ => ⟨y, h1, tn_mono R hs h2⟩
  have hsn := hs.trans ht
  have hsub : F^[n] ⁻¹' U \ Tn F K n ⊆ F^[n] ⁻¹' U \ Tn F K s :=
    sdiff_subset_sdiff_right (tn_mono R hsn)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hk hiJ hi hC
    obtain ⟨a1, a2, a3, a4⟩ := Z.rend_spec (Ct R t) (show i < Z.N ℓ by omega)
    have hjJ : rend Z (Ct R t) ℓ i ≤ J :=
      by
      by_contra h1
      rcases hlast with h2 | h2
      · omega
      · exact a4 J hiJ (by omega) h2
    have ep := pl_cons Z (Ct R t) (J := J) a1 hjJ hi a4
    generalize hj : rend Z (Ct R t) ℓ i = j at a1 a2 a3 a4 hjJ ep
    rcases eq_or_lt_of_le hjJ with h1 | h1
    · subst h1
      have hp := run_e T H Z hℓ ht hiJ hJ hY₂ a4
      rw [ep, List.Ico.self_empty, List.filter_nil, List.map_nil, List.map_cons,
        List.map_nil]
      refine Ch.single _ _ Y₂ ?_ fun h2 => (new_iff hsn Y₂).1 h2 hY₂s
      unfold Pth; rwa [Od_inter ht hi, Od_inter ht (hst hY₂s)]
    · have hN : j + 1 < Z.N ℓ := by omega
      have hY' : Z.src ℓ (j + 1) ∈ Ct R t := a3.resolve_left (by omega)
      have hY'' := hC j a1 h1
      have ht' := Z.tgt_src ℓ hℓ j hN
      have hnew := (new_iff (P := P) hsn (Z.src ℓ (j + 1)) (r := 2 * τ)).2 hY''
      have ih' :=
        ih (J - (j + 1)) (by omega) (j + 1) rfl h1 hY' fun r h2 h3 =>
          hC r (by omega) h3
      have hp := run_e T H Z hℓ ht a1 a2 ht' a4
      obtain ⟨f1, f2⟩ := vt_tgt T H Z hℓ hJ hY₂
      obtain ⟨g1, g2⟩ := vt_tgt T H Z hℓ a2 ht'
      obtain ⟨γ₀, k1, k2, k3⟩ :=
        Z.pass_push T H hℓ hN (X := F^[n] ⁻¹' U \ Tn F K s) (Φ.sub_new hnew) hsub
      have L1 :=
        (vt_leg T H Z.toCovers (Z.src ℓ i) (Z.lift ℓ i (Z.c ℓ i)).re).1.mono hsub
          (show _ ⊆ Ss (Tn F K s) (Od R P (2 * τ)) (Z.src ℓ i) by
            rw [← Od_inter ht hi]; exact Φ.sub_Ss _)
      have L2 :=
        (vt_leg T H Z.toCovers (fin Z ℓ J) (zend Z ℓ J).re).1.mono hsub
          (show _ ⊆ Tn F K s by rw [f1]; exact hole_sub hsn hY₂s)
      have L3 := (vt_leg T H Z.toCovers (fin Z ℓ j) (zend Z ℓ j).re).2
      rw [g1] at L3
      obtain ⟨a, b, m, q1, q2, q3, q4⟩ :=
        run_split L1 L2 (c_le_d Z hℓ a1 a2) (Z.d_le_c ℓ hℓ j hN)
          (c_le_d Z hℓ (show j + 1 ≤ J by omega) hJ)
          ((Z.leaf_cont hℓ).mono
            (Icc_subset_Icc (Z.le_c ℓ hℓ i (by omega)) (Z.d_le ℓ hℓ J hJ)))
          (leaf_free T H Z hℓ hsn hiJ hJ hY₂ hC) (vt_src Z hℓ (by omega)) f2
          (vt_src Z hℓ hN) (B₁ := vt (Z.Q (fin Z ℓ j)) τ (zend Z ℓ j).re)
          (by rw [g1]; exact L3) (vt_leg T H Z.toCovers (Z.src ℓ (j + 1)) _).2 k1 k2
          k3
      rw [ep, List.map_cons]
      refine
        Ch.cons (run Z ℓ i j) (Z.src ℓ i) (Z.src ℓ (j + 1)) _ (run Z ℓ (j + 1) J) _ a
          b m ?_ hnew ih' q1 q2 q3 q4
      unfold Pth; rwa [Od_inter ht hi, Od_inter ht hY']

end MLC.AlignCut
