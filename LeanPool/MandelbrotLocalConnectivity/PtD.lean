/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoreAC
public import LeanPool.MandelbrotLocalConnectivity.PtB

/-! # One bush: chains of disks and the hull

Package B3 of `notes-review/PartB-blueprint.md`. For a universal covering `p : 𝔻 → X`, `Nr p C x
y` says that every lift of `x` has a lift of `y` within distance `C`.

* `chain`: a segment that meets finitely many obstacles is replaced by a chain of disks and hops
  along the boundaries of the obstacles;
* `exists_lf`, `hop`: the lifts `l : S h → 𝔻` of an annular cover, and hops along its middle line;
* `Hull`: the disk without the lifted funnels; it is hyperbolically convex (`hullConv`). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof

noncomputable section
namespace MLC.Pt

/-! ## 1. Near points -/

/-- every lift of `x` has a lift of `y` within distance `C` -/
def Nr (p : ℂ → ℂ) (C : ℝ) (x y : ℂ) : Prop :=
  ∀ u, ‖u‖ < 1 → p u = x → ∃ w, ‖w‖ < 1 ∧ p w = y ∧ dd u w ≤ C

lemma Nr.trans {p : ℂ → ℂ} {C C' : ℝ} {x y z : ℂ} (h : Nr p C x y) (h' : Nr p C' y z) :
    Nr p (C + C') x z := fun u hu hx =>
  by
  obtain ⟨w, hw, h1, h2⟩ := h u hu hx
  obtain ⟨v, hv, h3, h4⟩ := h' w hw h1
  exact ⟨v, hv, h3, (dd_tri hu hw hv).trans (add_le_add h2 h4)⟩

lemma Nr.mono {p : ℂ → ℂ} {C C' : ℝ} {x y : ℂ} (h : Nr p C x y) (hC : C ≤ C') :
    Nr p C' x y := fun u hu hx => by
  obtain ⟨w, hw, h1, h2⟩ := h u hu hx
  exact ⟨w, hw, h1, h2.trans hC⟩

lemma dd_zero_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : dd 0 z ≤ Real.log 3 :=
  by
  have h1 : ‖z‖ < 1 := by linarith
  rw [Real.le_log_iff_exp_le (by norm_num), exp_dd (by simp) h1, pd_zero,
    div_le_iff₀ (by linarith)];
  linarith

lemma nr_ball {X : Set ℂ} {p : ℂ → ℂ} (hp : Univ X p) {x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : ball x r ⊆ X) (hy : ‖y - x‖ ≤ r / 2) : Nr p (Real.log 3) x y := fun u hu hx =>
  by
  obtain ⟨s, s1, s2, s3, s4⟩ :=
    hp.disk_section hr hb hu (by rw [hx]; exact mem_ball_self hr)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have m1 : MapsTo (fun t : ℂ => x + r * t) (ball 0 1) (ball x r) := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le];
    have := mem_ball1.1 ht; nlinarith
  have hz : ‖(y - x) / r‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_le_iff₀ hr]; linarith
  have e1 : x + r * ((y - x) / r) = y := by field_simp; ring
  have hyb : y ∈ ball x r := by rw [mem_ball, dist_eq_norm]; linarith
  have h1 :=
    dd_map (F := fun t => s (x + r * t)) (s1.comp (by fun_prop) m1) (s2.comp m1) (a := 0)
      (b := (y - x) / r) (by simp) (by linarith)
  simp only [mul_zero, add_zero, e1] at h1
  rw [hx] at s4
  rw [s4] at h1
  exact ⟨s y, mem_ball1.1 (s2 hyb), s3 y hyb, h1.trans (dd_zero_le hz)⟩

/-- the point at time `t` of the segment -/
def sg (x y : ℂ) (t : ℝ) : ℂ := x + t * (y - x)

lemma sg_cont (x y : ℂ) : Continuous (sg x y) := by unfold sg; fun_prop
lemma sg_zero (x y : ℂ) : sg x y 0 = x := by simp [sg]
lemma sg_one (x y : ℂ) : sg x y 1 = y := by simp [sg]
lemma sg_rev (x y : ℂ) (t : ℝ) : sg x y (1 - t) = sg y x t := by simp only [sg]; push_cast; ring
lemma sg_ball {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖sg x y t‖ < 1 :=
  by
  have h1 :=
    (convex_ball (0 : ℂ) 1) (mem_ball1.2 hx) (mem_ball1.2 hy) (sub_nonneg.2 ht.2) ht.1
      (by ring)
  rw [mem_ball1] at h1
  have e : sg x y t = (1 - t) • x + t • y := by rw [sg, real_smul, real_smul]; push_cast; ring
  rwa [e]
lemma sg_left (x y : ℂ) (s t : ℝ) : sg x (sg x y s) t = sg x y (t * s) := by
  simp only [sg]; push_cast; ring

lemma nr_seg {X : Set ℂ} {p : ℂ → ℂ} (hp : Univ X p) {x y : ℂ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ball (sg x y t) c ⊆ X) {n : ℕ} (hn : ‖y - x‖ ≤ n * (c / 2)) :
    Nr p (n * Real.log 3) x y :=
  by
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · have : y = x := by simpa [sub_eq_zero] using hn
    subst this; exact fun u hu h => ⟨u, hu, h, by simp [dd_self]⟩
  have n0' : (0 : ℝ) < n := by exact_mod_cast n0
  have key : ∀ k : ℕ, k ≤ n → Nr p (k * Real.log 3) x (sg x y (k / n)) := fun k => by
    induction k with
    | zero => exact fun _ u hu h => ⟨u, hu, by simp [sg, h], by simp [dd_self]⟩
    | succ k ih =>
      intro hk
      have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have h1 :=
        nr_ball hp hc (hb (k / n) ⟨by positivity, by rw [div_le_one n0']; linarith⟩) (y :=
          sg x y ((k + 1 : ℕ) / n))
          (by
            have e :
              sg x y ((k + 1 : ℕ) / n) - sg x y (k / n) = ((1 / n : ℝ) : ℂ) * (y - x) := by
              simp only [sg]; push_cast; ring
            rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
              one_div, inv_mul_le_iff₀ n0'];
            exact hn)
      exact ((ih (by omega)).trans h1).mono (le_of_eq (by push_cast; ring))
  have := key n le_rfl
  rwa [div_self n0'.ne', sg_one] at this

/-- the first point of a segment in the closure of an open set -/
lemma first_hit {x y : ℂ} {O : Set ℂ} (hO : IsOpen O) (hx : x ∉ O) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsO : sg x y s ∈ O) :
    ∃ t ∈ Icc (0 : ℝ) 1, sg x y t ∈ closure O \ O ∧ ∀ r ∈ Icc (0 : ℝ) t, sg x y r ∉ O :=
  by
  set T : Set ℝ := Icc 0 1 ∩ sg x y ⁻¹' O with hT
  have Tne : T.Nonempty := ⟨s, hs, hsO⟩
  have Tb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  have h0 : 0 ≤ sInf T := le_csInf Tne fun t ht => ht.1.1
  have h1 : sInf T ≤ s := csInf_le Tb ⟨hs, hsO⟩
  have hcl : sInf T ∈ closure T := csInf_mem_closure Tne Tb
  have h2 : sg x y (sInf T) ∈ closure O :=
    by
    have := image_closure_subset_closure_image (sg_cont x y) (mem_image_of_mem _ hcl)
    exact closure_mono (by rintro _ ⟨t, ht, rfl⟩; exact ht.2) this
  have h3 : sg x y (sInf T) ∉ O := fun h =>
    by
    have hne : sInf T ≠ 0 := fun e => hx (by rwa [e, sg_zero] at h)
    have hpos : 0 < sInf T := lt_of_le_of_ne h0 (Ne.symm hne)
    obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 (hO.preimage (sg_cont x y)) _ h
    have h5 : sInf T - min (ε / 2) (sInf T) ∈ T :=
      by
      have m1 := min_le_left (ε / 2) (sInf T); have m2 := min_le_right (ε / 2) (sInf T)
      have m3 : 0 < min (ε / 2) (sInf T) := by positivity
      exact
        ⟨⟨by linarith, by linarith [hs.2]⟩,
          h4 (by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
    have m3 : 0 < min (ε / 2) (sInf T) := by positivity
    linarith [csInf_le Tb h5]
  refine ⟨_, ⟨h0, h1.trans hs.2⟩, ⟨h2, h3⟩, fun r hr hrO => ?_⟩
  have := csInf_le Tb (show r ∈ T from ⟨⟨hr.1, hr.2.trans (h1.trans hs.2)⟩, hrO⟩)
  exact h3 (by rwa [le_antisymm this hr.2])

/-- the constants of `chain` -/
def ch (N C : ℝ) : ℕ → ℝ
  | 0 => N * Real.log 3
  | n + 1 => 2 * ch N C n + C

lemma ch_nonneg {N C : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) : ∀ n, 0 ≤ ch N C n
  | 0 => mul_nonneg hN (Real.log_nonneg (by norm_num))
  | n + 1 => by have := ch_nonneg hN hC n; simp only [ch]; linarith

lemma ch_mono {N C : ℝ} (hN : 0 ≤ N) (hC : 0 ≤ C) : Monotone (ch N C) :=
  monotone_nat_of_le_succ fun n => by have := ch_nonneg hN hC n; simp only [ch]; linarith

/--
**Chains around obstacles.** Points of the disk outside the open sets `O i` have distance `≥ c`
from the boundary of `X`, and points of `∂(O i)` are near each other; then all points outside the
`O i` are near each
other. -/
theorem chain {X : Set ℂ} {p : ℂ → ℂ} (hp : Univ X p) {ι : Type*} {O : ι → Set ℂ}
    (hO : ∀ i, IsOpen (O i)) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) {N : ℕ} (hN : 4 / c ≤ N)
    (far : ∀ a, ‖a‖ < 1 → (∀ i, a ∉ O i) → ball a c ⊆ X)
    (fr : ∀ i, ∀ a, ‖a‖ < 1 → a ∈ closure (O i) \ O i → ∀ l, a ∉ O l)
    (hop :
      ∀ i,
        ∀ a b,
          ‖a‖ < 1 →
            ‖b‖ < 1 → a ∈ closure (O i) \ O i → b ∈ closure (O i) \ O i → Nr p C a b)
    (I : Finset ι) :
    ∀ x y,
      ‖x‖ < 1 →
        ‖y‖ < 1 →
          (∀ i, x ∉ O i) →
            (∀ i, y ∉ O i) →
              (∀ i ∉ I, ∀ t ∈ Icc (0 : ℝ) 1, sg x y t ∉ O i) → Nr p (ch N C I.card) x y :=
  by
  classical
    induction I using Finset.induction_on with
  | empty =>
    intro x y hx hy _ _ hI
    refine
      nr_seg hp hc (fun t ht => far _ (sg_ball hx hy ht) fun i => hI i (by simp) t ht) ?_
    have h1 : ‖y - x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    rw [div_le_iff₀ hc] at hN; linarith
  | insert i J hiJ ih =>
    intro x y hx hy hxO hyO hI
    rw [Finset.card_insert_of_notMem hiJ]
    have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hI' : ∀ l ∉ J, l ≠ i → ∀ t ∈ Icc (0 : ℝ) 1, sg x y t ∉ O l := fun l hl hli =>
      hI l (by simp [hl, hli])
    by_cases hav : ∀ t ∈ Icc (0 : ℝ) 1, sg x y t ∉ O i
    · refine (ih x y hx hy hxO hyO fun l hl => ?_).mono (ch_mono N0 hC (Nat.le_succ _))
      by_cases h : l = i; exacts [h ▸ hav, hI' l hl h]
    push Not at hav
    obtain ⟨s, hs, hsO⟩ := hav
    obtain ⟨t₁, h1, h2, h3⟩ := first_hit (hO i) (hxO i) hs hsO
    obtain ⟨t₂, k1, k2, k3⟩ :=
      first_hit (y := x) (hO i) (hyO i) (s := 1 - s)
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by rwa [sg_rev])
    have a1 := sg_ball hx hy h1
    have b1 := sg_ball hy hx k1
    have t₂' : 1 - t₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [k1.2], by linarith [k1.1]⟩
    have r1 :=
      ih x (sg x y t₁) hx a1 hxO (fr i _ a1 h2) fun l hl t ht =>
        by
        rw [sg_left]
        by_cases h : l = i
        · rw [h]; exact h3 _ ⟨mul_nonneg ht.1 h1.1, mul_le_of_le_one_left h1.1 ht.2⟩
        · exact
            hI' l hl h _
              ⟨mul_nonneg ht.1 h1.1, (mul_le_of_le_one_left h1.1 ht.2).trans h1.2⟩
    have r2 := hop i _ _ a1 b1 h2 k2
    have r3 :=
      ih (sg y x t₂) y b1 hy (fr i _ b1 k2) hyO fun l hl t ht =>
        by
        have e : sg (sg y x t₂) y t = sg y x (t₂ * (1 - t)) := by
          simp only [sg]; push_cast
          ring
        have m1 : t₂ * (1 - t) ∈ Icc (0 : ℝ) t₂ := ⟨mul_nonneg k1.1 (by linarith [ht.2]),
            mul_le_of_le_one_right k1.1 (by linarith [ht.1])⟩
        rw [e]
        by_cases h : l = i
        · rw [h]; exact k3 _ m1
        · rw [← sg_rev]; exact hI' l hl h _ ⟨by linarith [m1.2, k1.2], by linarith [m1.1]⟩
    exact ((r1.trans r2).trans r3).mono (le_of_eq (by simp only [ch]; ring))

/-! ## 2. The lifts of an annular cover to the disk -/

/-- the lifts of a strip to the disk -/
def Lfs (p P : ℂ → ℂ) (h : ℝ) : Set (ℂ → ℂ) := {l | Sb h l ∧ ∀ z ∈ S h, p (l z) = P z}
/-- the middle line of a lift -/
def line (l : ℂ → ℂ) (h : ℝ) : Set ℂ := l '' {z | z.im = h / 2}

section
variable {Y : Set ℂ} {F : Filter ℂ} {P p : ℂ → ℂ} {h : ℝ}

/-- there is a lift through every point over the image -/
lemma exists_lf (A : AF Y F P h) (hp : Univ Y p) {z u : ℂ} (hz : z ∈ S h) (hu : ‖u‖ < 1)
    (he : p u = P z) : ∃ l ∈ Lfs p P h, l z = u :=
  by
  have hh := A.h_pos
  have hc := mem_ball1.1 (cs_mem hh hz)
  have hc2 : P (ds h (cs h z)) = P z := by rw [ds_cs hh hz]
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := transfer A.univ hp hc hu (by rw [hc2, he])
  obtain ⟨T', s1, s2, s3, s4, -⟩ := transfer hp A.univ hu hc (by rw [hc2, he])
  have hTT : ∀ x ∈ ball (0 : ℂ) 1, T (T' x) = x :=
    lift_eq (convex_ball (0 : ℂ) 1).isPreconnected (t1.continuousOn.comp s1.continuousOn s2)
      continuousOn_id (fun x hx => hp.inj_near (mem_ball1.1 (t2 (s2 hx))))
      (fun x hx => (t3 _ (mem_ball1.1 (s2 hx))).trans (s3 x (mem_ball1.1 hx)))
      (mem_ball1.2 hu) (show T (T' u) = u by rw [s4, t4])
  refine
    ⟨fun z => T (cs h z),
      ⟨⟨t1.comp (cs_diff hh) fun z hz => cs_mem hh hz, fun x hx y hy e => ?_, ?_⟩,
        fun z hz => by rw [t3 _ (mem_ball1.1 (cs_mem hh hz)), ds_cs hh hz]⟩,
      t4⟩
  · have hx' := mem_ball1.1 (cs_mem hh hx); have hy' := mem_ball1.1 (cs_mem hh hy)
    have h1 := t5 _ _ hx' hy'
    rw [show T (cs h x) = T (cs h y) from e, dd_self] at h1
    have := dd_eq_zero hx' hy' h1.ge
    rw [← ds_cs hh hx, this, ds_cs hh hy]
  · refine
      Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact t2 (cs_mem hh hz)) fun x hx =>
        ⟨ds h (T' x), ds_mem hh (s2 hx), ?_⟩
    simp only [cs_ds hh (s2 hx)]; exact hTT x hx

lemma mid_mem' (hh : 0 < h) {z : ℂ} (hz : z.im = h / 2) : z ∈ S h :=
  ⟨by rw [hz]; linarith, by rw [hz]; linarith⟩
lemma eq_mid {z : ℂ} (hz : z.im = h / 2) : z = z.re + h / 2 * I := by
  apply Complex.ext <;> simp [hz]

/-- points over the middle line are near each other -/
lemma hop (A : AF Y F P h) (hp : Univ Y p) {z w : ℂ} (hz : z.im = h / 2)
    (hw : w.im = h / 2) : Nr p (π / h) (P z) (P w) := fun u hu he =>
  by
  have hh := A.h_pos
  obtain ⟨l, ⟨l1, l2⟩, l3⟩ := exists_lf A hp (mid_mem' hh hz) hu he
  have hw' := mid_mem' hh hw
  obtain ⟨n, hnd⟩ : ∃ n : ℤ, n = ⌊z.re - w.re⌋ := ⟨_, rfl⟩
  have hn := add_int_S hw' n
  refine ⟨l (w + n), l1.lt hn, by rw [l2 _ hn, ap_int A _ hw'], ?_⟩
  have h2 : (w + (n : ℤ)).im = h / 2 := by simp [hw]
  rw [← l3, eq_mid hz, eq_mid h2, step hh l1]
  refine mul_le_of_le_one_right (by have := Real.pi_pos; positivity) ?_
  have h3 := Int.floor_le (z.re - w.re); have h4 := Int.lt_floor_add_one (z.re - w.re)
  rw [← hnd] at h3 h4
  simp only [add_re, intCast_re, abs_le]; constructor <;> linarith

/-- a full turn moves a point of the middle line by `π / h` -/
lemma turn_dist (hh : 0 < h) {l : ℂ → ℂ} (hl : Sb h l) {z : ℂ} (hz : z.im = h / 2) (n : ℤ) :
    dd (l z) (l (z + n)) = π / h * |(n : ℝ)| :=
  by
  have h2 : (z + (n : ℤ)).im = h / 2 := by simp [hz]
  rw [eq_mid h2, eq_mid hz]
  have := step hh hl z.re (z.re + n)
  simp only [add_re, ofReal_re, intCast_re, mul_re, div_ofNat_re, ofReal_im, I_re, I_im,
    div_ofNat_im, mul_zero, zero_div, mul_one, sub_self, add_zero] at this ⊢
  push_cast at this ⊢
  rw [this]; congr 1; rw [show z.re - (z.re + n) = -(n : ℝ) by ring, abs_neg]
end

/-! ## 3. The funnels of the holes -/

/--
the holes `Y j` of the disk with their annular covers, and the universal covering of the complement
-/
structure Bd {q : ℕ} [NeZero q] (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ)
    (h₀ : ℝ) (P₀ p : ℂ → ℂ) : Prop where
  holes : Holes (ball 0 1) Y
  inner : ∀ j, Height.AnnularCover (ball 0 1) (⋃ j, Y j) (Y j) (h j) (P j)
  outer : OuterCover (ball 0 1) (⋃ j, Y j) h₀ P₀
  univ : Univ (ball 0 1 \ ⋃ j, Y j) p

/-- the funnels: a hole with its half collar, or the outer half collar -/
def Fn {q : ℕ} (Y : ZMod q → Set ℂ) (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ)
    (P₀ : ℂ → ℂ) : Option (ZMod q) → Set ℂ
  | none => P₀ '' S (h₀ / 2)
  | some j => D (Y j) (P j) (h j / 2)

/-- the disk without the lifted funnels -/
def Hull {q : ℕ} (h : ZMod q → ℝ) (P : ZMod q → ℂ → ℂ) (h₀ : ℝ) (P₀ p : ℂ → ℂ) : Set ℂ :=
  {u |
    ‖u‖ < 1 ∧
      (∀ j, ∀ l ∈ Lfs p (P j) (h j), u ∉ l '' S (h j / 2)) ∧
        ∀ l ∈ Lfs p P₀ h₀, u ∉ l '' S (h₀ / 2)}

lemma half_compl {h : ℝ} {l : ℂ → ℂ} (hl : Sb h l) {u : ℂ} (hu : ‖u‖ < 1) :
    u ∉ l '' S (h / 2) ↔ u ∈ l '' {z | h / 2 ≤ z.im ∧ z.im < h} :=
  by
  constructor
  · intro h1
    obtain ⟨z, hz, rfl⟩ : u ∈ l '' S h := by rw [hl.2.2]; exact mem_ball1.2 hu
    exact ⟨z, ⟨by by_contra! h2; exact h1 ⟨z, ⟨hz.1, h2⟩, rfl⟩, hz.2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    have hh : 0 < h := by linarith [hw.1, hw.2]
    have := hl.2.1 ⟨hw.1, by linarith [hw.2]⟩ ⟨by linarith [hz.1], hz.2⟩ e
    rw [this] at hw; linarith [hw.2, hz.1]

/-- **[Blueprint, `HullConv`]** -/
theorem hullConv {q : ℕ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ p : ℂ → ℂ}
    (hh : ∀ j, 0 < h j) (hh₀ : 0 < h₀) : HConv (Hull h P h₀ P₀ p) :=
  by
  refine
    ⟨fun u hu => mem_ball1.2 hu.1, fun a ha b hb u hu =>
      ⟨hu.1, fun j l hl => ?_, fun l hl => ?_⟩⟩
  · rw [half_compl hl.1 hu.1]
    exact
      (halfConv (hh j) hl.1).2 a ((half_compl hl.1 ha.1).1 (ha.2.1 j l hl)) b
        ((half_compl hl.1 hb.1).1 (hb.2.1 j l hl)) hu
  · rw [half_compl hl.1 hu.1]
    exact
      (halfConv hh₀ hl.1).2 a ((half_compl hl.1 ha.1).1 (ha.2.2 l hl)) b
        ((half_compl hl.1 hb.1).1 (hb.2.2 l hl)) hu

section
variable {q : ℕ} {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ} {h₀ : ℝ} {P₀ : ℂ → ℂ}
lemma fn_sub {e : Option (ZMod q)} {x : ℂ} (hx : x ∈ allP P P₀ e '' S (allh h h₀ e / 2)) :
    x ∈ Fn Y h P h₀ P₀ e := by
  rcases e with _ | j
  exacts [hx, .inr hx]

/-- the part of a funnel outside the holes -/
lemma fn_out {e : Option (ZMod q)} {x : ℂ} (hx : x ∈ Fn Y h P h₀ P₀ e)
    (hxY : x ∉ ⋃ j, Y j) : x ∈ allP P P₀ e '' S (allh h h₀ e / 2) :=
  by
  rcases e with _ | j
  · exact hx
  · exact hx.resolve_left fun h1 => hxY (mem_iUnion.2 ⟨j, h1⟩)

end

namespace Bd
variable {q : ℕ} [NeZero q] {Y : ZMod q → Set ℂ} {h : ZMod q → ℝ} {P : ZMod q → ℂ → ℂ}
  {h₀ : ℝ} {P₀ p : ℂ → ℂ} (H : Bd Y h P h₀ P₀ p) (hR : Annul.ExtRiemann)
include H

lemma hpos (e : Option (ZMod q)) : 0 < allh h h₀ e := by
  rcases e with _ | j
  exacts [H.outer.pos, (H.inner j).pos]

include hR
lemma sys : Sys (ball 0 1 \ ⋃ j, Y j) (allF (ball 0 1) Y) (allP P P₀) (allh h h₀) :=
  CanonProof.sys H.holes hR H.inner H.outer

lemma af_in (j : ZMod q) : AF (ball 0 1 \ ⋃ j, Y j) (𝓝ˢ (Y j)) (P j) (h j) := (H.sys hR).af (some j)
lemma af_out : AF (ball 0 1 \ ⋃ j, Y j) (outF (ball 0 1)) P₀ h₀ := (H.sys hR).af none

/-- a hole does not meet the other funnels -/
lemma hole_fn {e : Option (ZMod q)} {j : ZMod q} {x : ℂ} (hx : x ∈ Y j)
    (he : x ∈ Fn Y h P h₀ P₀ e) : e = some j :=
  by
  rcases e with _ | i
  · obtain ⟨z, hz, rfl⟩ := he
    exact absurd (mem_iUnion.2 ⟨j, hx⟩) ((H.af_out hR).maps (half_sub (H.hpos none) hz)).2
  · rcases he with h1 | ⟨z, hz, rfl⟩
    · by_contra hne; exact disjoint_left.1 (H.holes.disj i j fun e => hne (by rw [e])) h1 hx
    · exact
        absurd (mem_iUnion.2 ⟨j, hx⟩)
          ((H.af_in hR i).maps (half_sub (H.hpos (some i)) hz)).2

/-- a point of a closed half collar in another open half collar -/
lemma closed_embed {e f : Option (ZMod q)} {z w : ℂ} (hz0 : 0 < z.im)
    (hz : z.im ≤ allh h h₀ e / 2) (hw : w ∈ S (allh h h₀ f / 2))
    (he : allP P P₀ e z = allP P P₀ f w) : e = f ∧ ∃ n : ℤ, w = z + n :=
  by
  have HS := H.sys hR
  have hh := H.hpos e
  have hzS : z ∈ S (allh h h₀ e) := ⟨hz0, by linarith⟩
  obtain ⟨T, T', L, hT⟩ := (HS.af e).exists_lift (HS.af f) hzS (half_sub (H.hpos f) hw) he
  have hc : Tendsto (fun s : ℝ => z - s * I) (𝓝[>] 0) (𝓝 z) :=
    by
    have : Continuous fun s : ℝ => z - s * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] 0, T (z - s * I) ∈ S (allh h h₀ f / 2) :=
    hc.eventually
      ((L.d.continuousOn.continuousAt ((isOpen_S _).mem_nhds hzS)).eventually
        (by rw [hT]; exact (isOpen_S _).mem_nhds hw))
  obtain ⟨s, h2, h3, h4⟩ := (h1.and (Ioo_mem_nhdsGT hz0)).exists
  obtain ⟨h5, n, hn⟩ := HS.triv L (z := z - s * I) ⟨by simpa using h4, by simp; linarith⟩ h2
  exact ⟨h5, n, by rw [← hT]; exact hn z hzS⟩

lemma fn_open (e : Option (ZMod q)) : IsOpen (Fn Y h P h₀ P₀ e) :=
  by
  have h1 :=
    CoreA.image_open ((H.sys hR).af e) (isOpen_S (allh h h₀ e / 2)) (half_sub (H.hpos e))
  rcases e with _ | j
  · exact h1
  · have hK : IsOpen (Y j ∪ P j '' S (h j / 4)) :=
      (H.inner j).collar.nhd _ (by linarith [(H.inner j).pos])
        (by linarith [(H.inner j).pos])
    have e : Fn Y h P h₀ P₀ (some j) = (Y j ∪ P j '' S (h j / 4)) ∪ P j '' S (h j / 2) := by
      rw [union_assoc,
        union_eq_right.2 (image_mono (S_mono (by linarith [(H.inner j).pos])))];
      rfl
    rw [e]; exact hK.union h1

/-- the boundary of a funnel in the disk is its middle curve -/
lemma fn_bdry {e : Option (ZMod q)} {a : ℂ} (ha : ‖a‖ < 1)
    (hc : a ∈ closure (Fn Y h P h₀ P₀ e) \ Fn Y h P h₀ P₀ e) :
    ∃ z, z.im = allh h h₀ e / 2 ∧ allP P P₀ e z = a :=
  by
  have HS := H.sys hR
  have hh := H.hpos e
  have haY : a ∉ ⋃ j, Y j := fun h1 =>
    by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1
    have h2 : a ∈ Fn Y h P h₀ P₀ (some j) := .inl hj
    obtain ⟨x, x1, x2⟩ :=
      mem_closure_iff_nhds.1 hc.1 _ ((H.fn_open hR (some j)).mem_nhds h2)
    have hne : e ≠ some j := fun h3 => hc.2 (h3 ▸ h2)
    by_cases hxY : x ∈ ⋃ i, Y i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hxY
      exact hne ((H.hole_fn hR hi x2).trans (H.hole_fn hR hi x1).symm)
    · obtain ⟨z, hz, h4⟩ := fn_out x2 hxY
      obtain ⟨w, hw, h5⟩ := fn_out x1 hxY
      exact hne (CoreA.embed HS hz hw (h4.trans h5.symm)).1
  by_contra! hno
  have h1 :
    a ∈ (ball 0 1 \ ⋃ j, Y j) \ allP P P₀ e '' {z | 0 < z.im ∧ z.im ≤ allh h h₀ e / 2} :=
    by
    refine ⟨⟨mem_ball1.2 ha, haY⟩, ?_⟩
    rintro ⟨z, hz, h2⟩
    rcases hz.2.lt_or_eq with h3 | h3
    · exact hc.2 (fn_sub ⟨z, ⟨hz.1, h3⟩, h2⟩)
    · exact hno z h3 h2
  obtain ⟨x, x1, x2⟩ :=
    mem_closure_iff_nhds.1 hc.1 _
      ((CoreA.low_open (HS.af e) H.holes.isOpen (CoreA.ends_disj H.holes e)
            (by linarith)).mem_nhds
        h1)
  obtain ⟨z, hz, h4⟩ := fn_out x2 x1.1.2
  exact x1.2 ⟨z, ⟨hz.1, hz.2.le⟩, h4⟩

/-- the middle curves are in no funnel -/
lemma mid_fn {e f : Option (ZMod q)} {z : ℂ} (hz : z.im = allh h h₀ e / 2) :
    allP P P₀ e z ∉ Fn Y h P h₀ P₀ f := fun h1 =>
  by
  have hh := H.hpos e
  have hzS : z ∈ S (allh h h₀ e) := ⟨by linarith, by linarith⟩
  obtain ⟨w, hw, h2⟩ := fn_out h1 (((H.sys hR).af e).maps hzS).2
  obtain ⟨rfl, n, rfl⟩ := H.closed_embed hR (by linarith) hz.le hw h2.symm
  have := hw.2; simp only [add_im, intCast_im, add_zero] at this; linarith

/-- the hull is over the points in no funnel -/
lemma hull_fn {u : ℂ} (hu : u ∈ Hull h P h₀ P₀ p) (e : Option (ZMod q)) :
    p u ∉ Fn Y h P h₀ P₀ e := fun h1 =>
  by
  obtain ⟨z, hz, h2⟩ := fn_out h1 (H.univ.maps (mem_ball1.2 hu.1)).2
  obtain ⟨l, l1, l2⟩ :=
    exists_lf ((H.sys hR).af e) H.univ (half_sub (H.hpos e) hz) hu.1 h2.symm
  rcases e with _ | j
  exacts [hu.2.2 l l1 ⟨z, hz, l2⟩, hu.2.1 j l l1 ⟨z, hz, l2⟩]

omit hR in
lemma fn_hull {u : ℂ} (hu : ‖u‖ < 1) (h1 : ∀ e, p u ∉ Fn Y h P h₀ P₀ e) :
    u ∈ Hull h P h₀ P₀ p :=
  by
  refine ⟨hu, fun j l hl => ?_, fun l hl => ?_⟩
  · rintro ⟨z, hz, rfl⟩;
    exact h1 (some j) (.inr ⟨z, hz, (hl.2 z (half_sub (H.hpos (some j)) hz)).symm⟩)
  · rintro ⟨z, hz, rfl⟩; exact h1 none ⟨z, hz, (hl.2 z (half_sub (H.hpos none) hz)).symm⟩

lemma line_hull {e : Option (ZMod q)} {l : ℂ → ℂ}
    (hl : l ∈ Lfs p (allP P P₀ e) (allh h h₀ e)) :
    line l (allh h h₀ e) ⊆ Hull h P h₀ P₀ p :=
  by
  rintro _ ⟨z, hz, rfl⟩
  have hzS := mid_mem' (H.hpos e) hz
  exact H.fn_hull (hl.1.lt hzS) fun f => by rw [hl.2 z hzS]; exact H.mid_fn hR hz

/-- **[Blueprint, 7.9, 7.10]** all points in no funnel are near each other -/
lemma nr_core {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hCh : ∀ e, π / allh h h₀ e ≤ C)
    (far : ∀ a, ‖a‖ < 1 → (∀ e, a ∉ Fn Y h P h₀ P₀ e) → ball a c ⊆ ball 0 1 \ ⋃ j, Y j)
    {N : ℕ} (hN : 4 / c ≤ N) {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hx' : ∀ e, x ∉ Fn Y h P h₀ P₀ e) (hy' : ∀ e, y ∉ Fn Y h P h₀ P₀ e) :
    Nr p (ch N C (q + 1)) x y :=
  by
  have h1 :=
    chain H.univ (H.fn_open hR) hc hC hN far
      (fun e a ha hc l => by
        obtain ⟨z, hz, rfl⟩ := H.fn_bdry hR ha hc
        exact H.mid_fn hR hz)
      (fun e a b ha hb hca hcb =>
        by
        obtain ⟨z, hz, rfl⟩ := H.fn_bdry hR ha hca
        obtain ⟨w, hw, rfl⟩ := H.fn_bdry hR hb hcb
        exact (hop ((H.sys hR).af e) H.univ hz hw).mono (hCh e))
      Finset.univ x y hx hy hx' hy' (fun e he => absurd (Finset.mem_univ e) he)
  rwa [Finset.card_univ, Fintype.card_option, ZMod.card] at h1

end Bd

end MLC.Pt
