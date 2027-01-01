/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfacePairB

/-! # The runs at time `m` and their pairs of ideal intervals ([Jas26a, Sections 3.3, 4])

`run_pair`: a run at time `m` determines a pair `Θ` for the covers at its first and its last disk;
`run_ne`: `I ≠ J` if it is not trivial. `test_lift`: every leaf with a run that is homotopic to it
in `U_N \ A_m` lifts,
over the heights of this run, to the annular cover at the first disk, from the image of the circle
of height `t` at `I` to the one at `J`; `test_lift_rev`: the same for the reversed homotopy, from
`J` to `I`. The images of
the circles have height at most `h' t / h i` (`Circ.bound`). -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open AlignM (OHomV OTriv OPath OHtp Beg)
open AlignActual (Hole Ct fin zend run runs nruns)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}
variable {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ}

/-! ## 36. Paths with a vertical beginning -/

/--
over `(0, 1/3]` the path `γ` is the vertical segment in the cover at `Y`, below the point `x + t i`
-/
def Vr (Q : ℂ → ℂ) (t : ℝ) (x : ℝ) (γ : ℝ → ℂ) : Prop :=
  ∀ u ∈ Ioc (0 : ℝ) (1 / 3), γ u = Q ((x : ℂ) + ((3 * u * t : ℝ) : ℂ) * I)

/--
`z` lies on the circle of height `t` of the annular cover at `Y`, seen through `X` in the cover at
time `m`
-/
def Circ (X : ℂ → ℂ) (t : ℝ) (z : ℂ) : Prop :=
  ∃ (x : ℝ) (k : ℤ), z = X ((x : ℂ) + (t : ℂ) * I) + k

section Vert
variable (T : Strips R U h P) (H : Fine R hn U h P t₀ η t) (Cv : Covers R h P t₀)
include T H

omit T [NeZero p] in
lemma vr_mem {x u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (1 / 3)) :
    ((x : ℂ) + ((3 * u * t : ℝ) : ℂ) * I) ∈ S (2 * t) :=
  by
  have := H.pos
  have h1 : ((x : ℂ) + ((3 * u * t : ℝ) : ℂ) * I).im = 3 * u * t := by simp
  constructor <;> rw [h1]
  · have := hu.1; positivity
  · nlinarith [hu.2]

omit [NeZero p] in
/-- a path with a vertical beginning at `Y` starts at the hole of `Y` -/
lemma vr_beg {m : ℕ} (hm : m ≤ n) {Y : R.Disk} (hY : Y ∈ Ct R m) {x : ℝ} {γ : ℝ → ℂ}
    (hv : Vr (Cv.Q Y) t x γ) : Beg γ (Y.val.2 ∩ Tn F K m) := fun O hO hB =>
  by
  have ht := H.pos
  obtain ⟨ε, h1, h2⟩ := Q_low T H Cv hO ((hole_sub hm hY).trans hB)
  refine ⟨min (1 / 3) (ε / (3 * t)), by positivity, fun u hu hd => ?_⟩
  have h3 : u ∈ Ioc (0 : ℝ) (1 / 3) := ⟨hu.1, (hd.trans_le (min_le_left _ _)).le⟩
  rw [hv u h3]
  refine h2 _ (vr_mem H h3) ?_
  have h4 : u * (3 * t) < ε :=
    (lt_div_iff₀ (by positivity)).1 (hd.trans_le (min_le_right _ _))
  have h5 : ((x : ℂ) + ((3 * u * t : ℝ) : ℂ) * I).im = 3 * u * t := by simp
  rw [h5]; linarith

variable {m : ℕ} {Y : R.Disk} {G : ℂ → ℂ} {h' : ℝ} (C : TCov R U m Y G h')
include C

omit H [NeZero p] in
/-- the image of the circle of height `t` is low in the cover at time `m` -/
lemma Circ.bound {X : ℂ → ℂ} (L : LowMap (Cv.Q Y) (h Y.val.1) G h' X)
    (H : Fine R hn U h P t₀ η t) {z : ℂ} (hz : Circ X t z) : z.im / h' ≤ t / h Y.val.1 :=
  by
  obtain ⟨x, k, rfl⟩ := hz
  have h1 : ((x : ℂ) + (t : ℂ) * I) ∈ S (h Y.val.1) :=
    by
    have h2 := (two_t H).2.2 Y.val.1
    have := H.pos
    constructor <;> simp <;> linarith
  have := L.bound T Cv C h1
  simpa using this

omit T [NeZero p] in
/-- **The disk and the height at the start**: if a lift of `γ` to the cover at `Y` is low at its
start, and `γ` begins vertically at `Y₂`, then `Y₂ = Y`, and over `1/3` the lift is on the image
of the circle of height `t`. -/
theorem vr_lift {Y₂ : R.Disk} {x : ℝ} {γ ψ : ℝ → ℂ} (hv : Vr (Cv.Q Y₂) t x γ) (L : Lf G h' γ ψ)
    (hl : LowS ψ) :
    Y₂ = Y ∧ ∀ X, LowMap (Cv.Q Y) (h Y.val.1) G h' X → Circ X t (ψ (1 / 3)) := by
  have ht := H.pos
  obtain ⟨t1, t2, t3⟩ := two_t H
  have him : ∀ u : ℝ, ((x : ℂ) + ((3 * u * t : ℝ) : ℂ) * I).im = 3 * u * t := fun u => by simp
  obtain rfl : Y₂ = Y := by
    obtain ⟨ε, h1, h2⟩ := C.low Y.val.2 (disk_open Y) inter_subset_left
    obtain ⟨δ, d1, d2⟩ := hl ε h1
    have hpos : 0 < min δ (1 / 3) := by positivity
    have h3 : min δ (1 / 3) / 2 ∈ Ioc (0 : ℝ) (1 / 3) := ⟨by linarith,
        by linarith [min_le_right δ (1 / 3)]⟩
    have h4 : min δ (1 / 3) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨h3.1, by linarith [h3.2]⟩
    have h5 := h2 _ (L.mem _ h4) (d2 _ h4 (by linarith [min_le_left δ (1 / 3)]))
    rw [L.eq _ h4, hv _ h3] at h5
    have h6 : Cv.Q Y₂ ((x : ℂ) + ((3 * (min δ (1 / 3) / 2) * t : ℝ) : ℂ) * I) ∈ Cv.Q Y₂ '' S (2 *
        t) := mem_image_of_mem _ (vr_mem H h3)
    rw [Cv.low Y₂ _ t1 t2] at h6
    exact disk_unique h6.1.1 h5
  refine ⟨rfl, fun X hX => ?_⟩
  have hS : ∀ u ∈ Ioc (0 : ℝ) (1 / 3), ((x : ℂ) + ((3 * u * t : ℝ) : ℂ) * I) ∈ S (h Y₂.val.1) :=
      fun u hu => S_mono (t3 _).le (vr_mem H hu)
  have hI : ∀ u ∈ Ioc (0 : ℝ) (1 / 3), u ∈ Ioo (0 : ℝ) 1 := fun u hu => ⟨hu.1, by linarith [hu.2]⟩
  have hXm : ∀ u ∈ Ioc (0 : ℝ) (1 / 3), X ((x : ℂ) + ((3 * u * t : ℝ) : ℂ) * I) ∈ S h' :=
      fun u hu => hX.maps (hS u hu)
  have hXe : ∀ u ∈ Ioc (0 : ℝ) (1 / 3), G (X ((x : ℂ) + ((3 * u * t : ℝ) : ℂ) * I)) = G (ψ u) :=
      fun u hu => by rw [hX.eq _ (hS u hu), L.eq u (hI u hu), hv u hu]
  have hXc : ContinuousOn (fun u : ℝ => X ((x : ℂ) + ((3 * u * t : ℝ) : ℂ) * I)) (Ioc 0 (1 / 3))
      := hX.cont.comp (by fun_prop) hS
  -- both lifts are low near `0`
  obtain ⟨ε, hε, h3⟩ := C.inj
  obtain ⟨δ, d1, d2⟩ := hl ε hε
  obtain ⟨δ', e1, e2⟩ := hX.low ε hε
  have hpos : 0 < min (min δ (1 / 3)) (δ' / (3 * t)) := by positivity
  obtain ⟨u, hu⟩ : ∃ u, u = min (min δ (1 / 3)) (δ' / (3 * t)) / 2 := ⟨_, rfl⟩
  have u1 : u < δ := by have := (min_le_left (min δ (1 / 3))
    (δ' / (3 * t))).trans (min_le_left _ _); linarith
  have u2 : u ∈ Ioc (0 : ℝ) (1 / 3) := ⟨by linarith, by have :=
      (min_le_left (min δ (1 / 3)) (δ' / (3 * t))).trans (min_le_right _ _); linarith⟩
  have u3 : u * (3 * t) < δ' := (lt_div_iff₀ (by positivity)).1 (by
    have := min_le_right (min δ (1 / 3)) (δ' / (3 * t)); linarith)
  obtain ⟨k, hk⟩ := h3 _ (hXm u u2) _ (L.mem u (hI u u2)) (e2 _ (hS u u2) (by rw [him]; linarith))
      (d2 u (hI u u2) u1) (hXe u u2)
  have hSk : ∀ {z : ℂ}, z ∈ S h' → z + k ∈ S h' := fun hz => by simpa [S] using hz
  have h4 := C.uniq isPreconnected_Ioc (L.cont.mono hI) (hXc.add continuousOn_const)
      (fun u hu => L.mem u (hI u hu)) (fun u hu => hSk (hXm u hu))
    (fun u hu => (hXe u hu).symm.trans (C.per k (hXm u hu)).symm) u2 hk (1 / 3) ⟨by norm_num,
        le_rfl⟩
  refine ⟨x, k, ?_⟩
  have h5 : ((3 * (1 / 3) * t : ℝ) : ℂ) = (t : ℂ) := by congr 1; ring
  rw [h4]
  change X ((x : ℂ) + ((3 * (1 / 3) * t : ℝ) : ℂ) * I) + k = _
  rw [h5]

end Vert

/-! ## 37. The runs -/

namespace SegData
variable (Z : SegData R hn E t₀ η t) {ℓ : Fin D.m × ℝ} {i j : ℕ}

/-- a run begins vertically at its first disk -/
lemma run_vr : Vr (Z.Q (Z.src ℓ i)) t (Z.lift ℓ i (Z.c ℓ i)).re (run Z ℓ i j) := fun u hu =>
  by unfold run; exact ite_eq_left hu.2

/-- the leaf over the middle third of a run -/
lemma run_mid {u : ℝ} (hu : u ∈ Icc (1 / 3 : ℝ) (2 / 3)) (hℓ : ℓ ∈ Z.L) (hi : i < Z.N ℓ) :
    run Z ℓ i j u = lp D.qh (ℓ, Z.c ℓ i + (3 * u - 1) * (Z.d ℓ j - Z.c ℓ i)) :=
  by
  unfold run
  rcases hu.1.eq_or_lt with h1 | h1
  · subst h1
    have h2 := Z.lift_on ℓ hℓ i hi
    have h3 : Z.c ℓ i ∈ Z.J ℓ i := (Z.J_sub ℓ hℓ i hi).1 ⟨le_rfl, Z.c_lt_d ℓ hℓ i hi⟩
    have h4 := h2.eq _ h3
    have h5 :
      (((Z.lift ℓ i (Z.c ℓ i)).re : ℂ) + ((3 * (1 / 3) * t : ℝ) : ℂ) * I) =
        Z.lift ℓ i (Z.c ℓ i) :=
      by apply Complex.ext <;> simp [Z.lift_start ℓ hℓ i hi]
    rw [ite_eq_left le_rfl, h5, h4]; norm_num
  · rw [ite_eq_right (not_le.2 h1), ite_eq_left hu.2]

variable (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
include T H

/-- the reversed run begins vertically at the last disk -/
lemma run_vr_flip (hℓ : ℓ ∈ Z.L) (hi : i < Z.N ℓ) (hj : j < Z.N ℓ) {Y : R.Disk}
    (hY : Z.tgt ℓ j = some Y) : Vr (Z.Q Y) t (zend Z ℓ j).re (AlignM.flip (run Z ℓ i j)) :=
  fun u hu => by
  obtain ⟨h1, -, h3, h4⟩ := Z.zend_spec T H hℓ hj hY
  rcases hu.2.eq_or_lt with h5 | h5
  · subst h5
    have h6 : (((zend Z ℓ j).re : ℂ) + ((3 * (1 / 3) * t : ℝ) : ℂ) * I) = zend Z ℓ j := by
      apply Complex.ext <;> simp [h3]
    change run Z ℓ i j (1 - 1 / 3) = _
    rw [h6, h4, Z.run_mid (by constructor <;> norm_num) hℓ hi]
    congr 2; ring
  · change run Z ℓ i j (1 - u) = _
    unfold run
    rw [ite_eq_right (by linarith : ¬1 - u ≤ 1 / 3),
      ite_eq_right (by linarith : ¬1 - u ≤ 2 / 3), h1, sub_sub_cancel]

omit T H in
/-- a run has positive length -/
lemma c_lt_d' (hℓ : ℓ ∈ Z.L) (hij : i ≤ j) (hj : j < Z.N ℓ) : Z.c ℓ i < Z.d ℓ j :=
  by
  rcases hij.eq_or_lt with rfl | h1
  · exact Z.c_lt_d ℓ hℓ i hj
  · exact
      (Z.c_lt_d ℓ hℓ i (h1.trans hj)).trans_le
        ((AlignActual.d_le_c Z hℓ h1 hj).trans (Z.c_lt_d ℓ hℓ j hj).le)

variable {m : ℕ} {Y Y' : R.Disk} {G G' : ℂ → ℂ} {r r' : ℝ} (C : TCov R U m Y G r)
  (C' : TCov R U m Y' G' r')
include C C'

/--
**A run determines a pair of ideal intervals** for the covers at its first and at its last disk.
-/
theorem run_pair (hDC : Pseudo.DiskChart) (hm : m ≤ n) (hℓ : ℓ ∈ Z.L)
    (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) {q : ℕ × ℕ} (hq : q ∈ runs Z (Ct R m) ℓ)
    (h1 : Z.src ℓ q.1 = Y) (h2 : Z.tgt ℓ q.2 = some Y') (hY' : Y' ∈ Ct R m) :
    ∃ Θ φ, Chg G r G' r' Θ ∧ Joins G r Θ (run Z ℓ q.1 q.2) φ :=
  by
  obtain ⟨a1, a2⟩ := Z.run_path T H hDC hℓ hor hm hq
  obtain ⟨b1, b2, b3⟩ := Z.mem_runs.1 hq
  obtain ⟨-, b4⟩ := AlignActual.runs_le Z hq
  subst h1
  exact
    exists_pair C.toACov C'.toACov a1 a2 (vr_beg T H Z.toCovers hm b2 Z.run_vr)
      (vr_beg T H Z.toCovers hm hY' (Z.run_vr_flip T H hℓ b1 b4 h2))

omit C' T H in
/-- **`I ≠ J` for a non-trivial run**: its lift tends to the upper line at the end. -/
theorem run_ne {Θ : ℂ → ℂ} {φ : ℝ → ℂ} (hp : OPath (Tn F K m) (run Z ℓ i j))
    (hnt : ¬OTriv (F^[n] ⁻¹' U) (Tn F K m) (run Z ℓ i j))
    (J : Joins G r Θ (run Z ℓ i j) φ) : HighE r φ :=
  C.high_of_not_triv inter_subset_right hp hnt J.lf J.low

omit C' T H C in
/-- the part of a lift of a run over the middle third, as a lift of the leaf -/
lemma piece (hℓ : ℓ ∈ Z.L) (hi : i < Z.N ℓ) (hcd : Z.c ℓ i < Z.d ℓ j) {ψ : ℝ → ℂ}
    (L : Lf G r (run Z ℓ i j) ψ) :
    ∃ w : ℝ → ℂ,
      ContinuousOn w (Icc (Z.c ℓ i) (Z.d ℓ j)) ∧
        (∀ y ∈ Icc (Z.c ℓ i) (Z.d ℓ j), w y ∈ S r ∧ G (w y) = lp D.qh (ℓ, y)) ∧
          w (Z.c ℓ i) = ψ (1 / 3) ∧ w (Z.d ℓ j) = ψ (2 / 3) :=
  by
  obtain ⟨c, hc⟩ : ∃ c, c = Z.c ℓ i := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Z.d ℓ j := ⟨_, rfl⟩
  rw [← hc, ← hd] at hcd ⊢
  have h0 : 0 < d - c := by linarith
  let s : ℝ → ℝ := fun y => 1 / 3 + (y - c) / (d - c) / 3
  have hs : ∀ y ∈ Icc c d, s y ∈ Icc (1 / 3 : ℝ) (2 / 3) := fun y hy =>
    by
    have h1 : 0 ≤ (y - c) / (d - c) := div_nonneg (by linarith [hy.1]) h0.le
    have h2 : (y - c) / (d - c) ≤ 1 := (div_le_one h0).2 (by linarith [hy.2])
    constructor <;> simp only [s] <;> linarith
  have hs' : ∀ y ∈ Icc c d, s y ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨by linarith [(hs y hy).1], by linarith [(hs y hy).2]⟩
  refine
    ⟨fun y => ψ (s y), L.cont.comp (by fun_prop) hs', fun y hy => ⟨L.mem _ (hs' y hy), ?_⟩,
      ?_, ?_⟩
  · rw [L.eq _ (hs' y hy), Z.run_mid (hs y hy) hℓ hi, ← hc, ← hd]
    congr 2; simp only [s]; field_simp; ring
  · simp [s]
  · simp only [s]; rw [div_self h0.ne']; norm_num

/--
**The lemma for `test`**: let `φ` be a lift of `γ` that joins `I` and `J`, and let a run of `ℓ` be
homotopic to `γ` in `U_N \ A_m`. Then it starts at the disk of `I`, ends at the disk of `J`, and
over its heights `ℓ` lifts to the
annular cover at `I`, from the image of the circle of height `t` at `I` to that at `J`. -/
theorem test_lift {Θ : ℂ → ℂ} (X : Chg G r G' r' Θ) {γ φ : ℝ → ℂ} (J : Joins G r Θ γ φ)
    (hℓ : ℓ ∈ Z.L) (hij : i ≤ j) (hj : j < Z.N ℓ) {Y₂ : R.Disk} (h2 : Z.tgt ℓ j = some Y₂)
    (e : OHomV (F^[n] ⁻¹' U) (Tn F K m) γ (run Z ℓ i j)) :
    Z.src ℓ i = Y ∧
      Y₂ = Y' ∧
        ∃ w : ℝ → ℂ,
          ContinuousOn w (Icc (Z.c ℓ i) (Z.d ℓ j)) ∧
            (∀ y ∈ Icc (Z.c ℓ i) (Z.d ℓ j), w y ∈ S r ∧ G (w y) = lp D.qh (ℓ, y)) ∧
              (∀ X₁, LowMap (Z.Q Y) (h Y.val.1) G r X₁ → Circ X₁ t (w (Z.c ℓ i))) ∧
                ∀ X₂, LowMap (Z.Q Y') (h Y'.val.1) G' r' X₂ → Circ X₂ t (Θ (w (Z.d ℓ j))) :=
  by
  have hi := hij.trans_lt hj
  obtain ⟨ψ, j1⟩ := pair_hom C.toACov C'.toACov X e J
  obtain ⟨a1, a2⟩ := vr_lift H Z.toCovers C Z.run_vr j1.lf j1.low
  obtain ⟨b1, b2⟩ :=
    vr_lift H Z.toCovers C' (Z.run_vr_flip T H hℓ hi hj h2) (X.lf j1.lf).flip
      (lowS_flip.2 j1.high)
  obtain ⟨w, w1, w2, w3, w4⟩ := Z.piece hℓ hi (Z.c_lt_d' hℓ hij hj) j1.lf
  refine ⟨a1, b1, w, w1, w2, fun X₁ hX => w3 ▸ a2 X₁ hX, fun X₂ hX => ?_⟩
  have := b2 X₂ hX
  simp only [AlignM.flip] at this
  rw [w4]; rwa [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at this

/--
**The lemma for `test`, for the reversed homotopy**: the run starts at the disk of `J` and ends at
the disk of `I`.
-/
theorem test_lift_rev {Θ : ℂ → ℂ} (X : Chg G r G' r' Θ) {γ φ : ℝ → ℂ} (J : Joins G r Θ γ φ)
    (hℓ : ℓ ∈ Z.L) (hij : i ≤ j) (hj : j < Z.N ℓ) {Y₂ : R.Disk} (h2 : Z.tgt ℓ j = some Y₂)
    (e : OHomV (F^[n] ⁻¹' U) (Tn F K m) γ (AlignM.flip (run Z ℓ i j))) :
    Z.src ℓ i = Y' ∧
      Y₂ = Y ∧
        ∃ w : ℝ → ℂ,
          ContinuousOn w (Icc (Z.c ℓ i) (Z.d ℓ j)) ∧
            (∀ y ∈ Icc (Z.c ℓ i) (Z.d ℓ j), w y ∈ S r ∧ G (w y) = lp D.qh (ℓ, y)) ∧
              (∀ X₂, LowMap (Z.Q Y') (h Y'.val.1) G' r' X₂ → Circ X₂ t (Θ (w (Z.c ℓ i)))) ∧
                ∀ X₁, LowMap (Z.Q Y) (h Y.val.1) G r X₁ → Circ X₁ t (w (Z.d ℓ j)) :=
  by
  have hi := hij.trans_lt hj
  obtain ⟨ψ, j1, j2, j3⟩ := pair_hom_rev C.toACov C'.toACov X e J
  obtain ⟨a1, a2⟩ := vr_lift H Z.toCovers C' Z.run_vr (X.lf j1) j3
  obtain ⟨b1, b2⟩ :=
    vr_lift H Z.toCovers C (Z.run_vr_flip T H hℓ hi hj h2) j1.flip (lowS_flip.2 j2)
  obtain ⟨w, w1, w2, w3, w4⟩ := Z.piece hℓ hi (Z.c_lt_d' hℓ hij hj) j1
  refine ⟨a1, b1, w, w1, w2, fun X₂ hX => w3 ▸ a2 X₂ hX, fun X₁ hX => ?_⟩
  have := b2 X₁ hX
  simp only [AlignM.flip] at this
  rw [w4]; rwa [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at this

end SegData

/-! ## 38. Small scales -/

end MLC.Surf
