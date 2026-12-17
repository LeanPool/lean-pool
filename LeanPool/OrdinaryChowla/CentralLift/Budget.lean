/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Descent
public import LeanPool.OrdinaryChowla.CentralLift.Terminal
public import LeanPool.OrdinaryChowla.Forbidden.Single
public import LeanPool.OrdinaryChowla.PrimeTwist.PolynomialEdge

/-! # One quantitative budget for the concrete lifting geometry -/

@[expose] public section
noncomputable section

/-! ## From a comparison on one physical window to the initial relation -/

section

open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

/-- A uniform radius for the input comparisons. -/
def startCost (d : ℕ) (K : ℝ) :=
  max ((3 : ℝ) ^ (d + 1)) (windowCost d * K * (((d : ℝ) + 1) * 3) ^ d)

lemma startCost_ge (d : ℕ) (K : ℝ) : 1 ≤ startCost d K :=
  (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).trans (le_max_left _ _)

lemma relative_location {p q X Y t Q : ℝ} (hQ : 0 < Q) (hp : Q ≤ p) (hq : q ≤ 2 * Q)
    (hq' : 0 ≤ q) (h : |p * X - q * Y| ≤ Q / 10) :
    1 + |q * t - X| ≤ 3 * (1+|p * t - Y|) := by
  have hp' := hQ.trans_le hp
  have hq'' : q / p ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
  have he : q * t - X = (q / p) * (p * t - Y) - (p * X - q * Y) / p := by field_simp; ring
  rw [he]
  have h₁ : |q / p * (p * t - Y)| ≤ 2 * |p * t - Y| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hq' hp'.le)]
    exact mul_le_mul_of_nonneg_right hq'' (abs_nonneg _)
  have h₂ : |(p * X - q * Y) / p| ≤ 1 := by
    rw [abs_div, abs_of_pos hp', div_le_iff₀ hp']
    linarith
  linarith [abs_sub (q / p * (p * t - Y)) ((p * X - q * Y) / p), abs_nonneg (p * t - Y)]

lemma window_radius {h t x Q : ℝ} {q : ℕ} (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) :
    |t - h * x / q| ≤ (1+|q * t / h - x|) * (h / Q) := by
  have hp := hQ.trans_le hq
  rw [show t - h * x / q = (q * t / h - x) * (h / q) by field_simp, abs_mul, abs_of_pos
    (by positivity : 0 < h / q)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (div_le_div_of_nonneg_left hh.le hQ hq) (by positivity) (by positivity)

lemma start_bound {d : ℕ} {A K : ℝ} (_hk : 0 ≤ K) (ha : 1 ≤ A) :
    windowCost d * K * (((d : ℝ) + 1) * (3 * A)) ^ d ≤ startCost d K * A ^ (d + 1) := by
  rw [← mul_assoc ((d : ℝ) + 1), mul_pow, ← mul_assoc]
  exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha (Nat.le_succ _))
    (pow_nonneg (zero_le_one.trans ha) _) (zero_le_one.trans (startCost_ge d K))

omit [Fintype ι] in
lemma as_local {K T R : ℝ} {e : ι → ℝ} {g : ℝ} (hk : 0 ≤ K)
    (hr : 1 ≤ R) (hle : T ≤ R)
    (he : ∀ i, |e i| ≤ K * T) (hg : |g| ≤ K * T) : Local K R e g := by
  have hR : R ≤ R ^ 2 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 2 by decide)
  exact ⟨fun i => (he i).trans (mul_le_mul_of_nonneg_left hle hk),
    hg.trans (mul_le_mul_of_nonneg_left (hle.trans hR) hk)⟩

namespace Charts
variable {G : Charts α ι} {x y : α} {p q : ℕ} {K : ℝ} {A : Coeff} {c : Hor ι}

/-- The original polynomial comparison on the window attached to the first vertex. -/
abbrev Original (G : Charts α ι) (x y : α) (p q : ℕ) (K : ℝ) (c : Hor ι) (A : Coeff) :=
  PolynomialEdge G.B G.d (G.v x) (G.v y) (G.z x) (G.z y) p q c A K
    (G.h * G.X x / q) (G.h / G.Q)

/-- Every retained edge has horizontal and central witnesses on its original window. -/
def Input (G : Charts α ι) (K : ℝ) (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p, q) ∈ E x y → ∃ c A, Nonempty (G.Original x y p q K c A)

lemma compare_input (hK : 0 ≤ K) (hp : p ∈ G.P) (hq : q ∈ G.P)
    (hloc : |p * G.X x - q * G.X y| ≤ G.Q / 10) (h : G.Original x y p q K c A) :
    G.Comp (startCost G.d K) (x, p) (y, q) c (truncate G.d A) := by
  have h0 := G.hpos
  have hQ := G.pos.Qpos
  have hC := startCost_ge G.d K
  have hC' := zero_le_one.trans hC
  have hp' := G.pos.band _ hp
  have hq' := G.pos.band _ hq
  refine ⟨hloc.trans ?_, degree_truncate _ _, 0, ?_⟩
  · apply le_trans _ (le_mul_of_one_le_left hQ.le hC)
    linarith
  intro t
  let a := 1+|q * t / G.h - G.X x|
  let b := 1+|p * t / G.h - G.X y|
  have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have hb : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have hab : a ≤ 3 * b := by
    simpa only [a, b, mul_div_assoc] using
      relative_location (t := t / G.h) hQ hp'.1 hq'.2 (Nat.cast_nonneg _) hloc
  have hba : b ≤ 3 * a := by
    simpa only [a, b, mul_div_assoc] using
      relative_location (t := t / G.h) hQ hq'.1 hp'.2 (Nat.cast_nonneg _)
        ((abs_sub_comm _ _).le.trans hloc)
  let r := min a b
  have hr : 1 ≤ r := le_min ha hb
  have har : a ≤ 3 * r := by
    rcases le_total a b with hl | hl
    · rw [show r = a from min_eq_left hl]
      linarith
    rwa [show r = b from min_eq_right hl]
  have ht := (window_radius (x := G.X x) (t := t) h0 hQ hq'.1).trans
    (mul_le_mul_of_nonneg_right har (by positivity : 0 ≤ G.h / G.Q))
  obtain ⟨e, g, he, hg, hx, hy⟩ := PolynomialEdge.enlarge h hK
    (by positivity) ht (by linarith) (start_bound hK hr)
  rw [eval_truncate, Int.cast_zero, add_zero]
  refine ⟨hC, G.weight_ge _ _, G.weight_ge _ _, ?_, ?_, e, g, ⟨hx, hy⟩, ?_, ?_⟩
  · have hi := pow_le_pow_left₀ (zero_le_one.trans hb) hba G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans ha) _))
  · have hi := pow_le_pow_left₀ (zero_le_one.trans ha) hab G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans hb) _))
  · exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
      (min_le_left _ _) G.n) he hg
  exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
    (min_le_right _ _) G.n) he hg

end Charts
end Chowla.CentralLift

/-! # Marked path uniqueness from horizontal exclusion -/

namespace Chowla.CentralLift.Charts

variable {α ι : Type*} [Fintype ι] {G : Charts α ι} {C L : ℝ}
  {x y : α} {a b p q : ℕ} {c f : Hor ι} {A B : Coeff}

lemma Compare.anchor (h : G.Compare C x y a b c A) (ha : 0 < a) :
    ∃ k : ℤ, ∀ t : ℝ, Controlled G.B C (G.weight x t) (G.weight y (b * (t / a)))
      (vectorEval G.d (G.v x) t) (vectorEval G.d (G.v y) (b * (t / a)))
      (coeffEval G.d (G.z x) t) (coeffEval G.d (G.z y) (b * (t / a)))
      c (rightEval G.d A (t / a) + k) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun t => ?_⟩
  simpa only [mul_div_cancel₀ _ (show (a : ℝ) ≠ 0 by positivity)] using hk (t / a)

lemma Compare.discrepancy (ha : 0 < a)
    (h : G.Compare (G.ceiling L) x y a b c A)
    (k : G.Compare (G.ceiling L) x y a b f B) :
    (∀ i, |(form G.B (c - f) i : ℝ)| ≤ G.height L) ∧
    ∃ j : ℤ, ∀ t : ℝ, |t - G.h * G.X x| ≤ G.h →
      |G.test x (form G.B (c - f)) t +
        ((rightEval G.d A (t / a) + j) - rightEval G.d B (t / a))| ≤ G.accuracy L := by
  obtain ⟨m, hm⟩ := h.anchor ha
  obtain ⟨n, hn⟩ := k.anchor ha
  constructor
  · have hw : G.weight x (G.h * G.X x) ≤ 2 ^ G.n := by
      rw [G.weight_center]
      exact one_le_pow₀ (by norm_num)
    exact form_bound G.hB ((hm _).difference G.hB (hn _) hw).1
  refine ⟨m - n + lattice G.B c f, ?_⟩
  intro t ht
  have hw : G.weight x t ≤ 2 ^ G.n := by
    simpa using G.weight_small (x := x) (q := 1) (t := t) one_pos (by simpa)
  have hh := ((hm t).difference G.hB (hn t) hw).2
  rw [test, linear_form, Int.cast_add, Int.cast_sub, accuracy, K]
  convert hh using 2
  ring

/-- Outside the exceptional primes, no short nonzero horizontal vector gives a close
polynomial fit. -/
def Clean (G : Charts α ι) (L : ℝ) (bad : α → Finset ℕ) :=
  ∀ (x : α) (u : Hor ι), u ≠ 0 → (∀ i, |(u i : ℝ)| ≤ G.height L) →
    ∀ p ∈ G.P, ∀ q ∈ G.P, p ∉ bad x → q ∉ bad x →
      ∀ D : Coeff, ¬∀ t : ℝ, |t - G.h * G.X x| ≤ G.h →
        |G.test x u t - rightEval G.d D (t / (p * q : ℕ))| ≤ G.accuracy L

lemma Clean.unique {bad : α → Finset ℕ} (hc : G.Clean L bad) (hl : G.Long L)
    (hp : p ∈ G.P) (hq : q ∈ G.P) (hxp : p ∉ bad x) (hxq : q ∉ bad x)
    (h : G.Compare (G.ceiling L) x y (p * q) b c A)
    (k : G.Compare (G.ceiling L) x y (p * q) b f B) :
    ∀ i : ℕ, 0 < i → i ≤ G.d → A i = B i := by
  have ha : 0 < p * q := Nat.mul_pos (G.pos.prime _ hp).pos (G.pos.prime _ hq).pos
  obtain ⟨hform, j, hj⟩ := Compare.discrepancy ha h k
  have hf : form G.B (c - f) = 0 := by
    by_contra hne
    apply hc x _ hne hform p hp q hq hxp hxq (plusConst (B - A) (-j))
    intro t ht
    rw [plusConst_eval, sub_eq_add_neg B A, eval_add, eval_neg, Int.cast_neg]
    convert hj t ht using 2
    ring
  intro i hi hid
  have he (t : ℝ) (ht : |t - G.h * G.X x| ≤ G.h) :
      |(rightEval G.d A (t / (p * q : ℕ)) + j) - (rightEval G.d B (t / (p * q : ℕ)) + (0 : ℤ))| ≤
        G.accuracy L := by
    simpa only [hf, test, linear_zero, zero_add, Int.cast_zero, add_zero] using hj t ht
  have heq := compare_scaled ha ha he (G.long_pair hl hp hq) i hi hid
  exact mul_right_cancel₀ (show ((p * q : ℕ) : ℤ) ^ i ≠ 0 by positivity) heq

/-- Comparison radii obtained by iterating the enlargement rule. -/
def levels (G : Charts α ι) (L : ℝ) : ℕ → ℝ
  | 0 => L
  | n + 1 => G.jump (levels G L n)

lemma levels_mono (G : Charts α ι) (L : ℝ) : Monotone (G.levels L) :=
  monotone_nat_of_le_succ fun _ => G.jump_large _

/-- A comparison at a positive iteration of the radius bound. -/
def Path (G : Charts α ι) (L : ℝ) (n : ℕ) (x y : α) (a b : ℕ) (A : Coeff) : Prop :=
  1 ≤ n ∧ ∃ c, G.Compare (G.levels L n) x y a b c A

/-- Separation of distinct central lifts obtained from the exclusion of horizontal fits. -/
def separation {bad : α → Finset ℕ} (hC : 1 / 10 ≤ C) (hw : G.Wide L)
    (hc : G.Clean L bad) (hl : G.Long L) :
    Separation (G.geometry C L hC hw) where
  bad := bad
  Path := G.Path L
  one := by
    intro x y p q r c A hp hq hr h
    change G.Comp L (x, p) (y, q) c A at h
    exact ⟨le_rfl, c, (h.2.2.dilate r).mono (G.jump_large L)⟩
  append := by
    rintro n x y z a b d A B hn ⟨h₁, c, hc⟩ ⟨_, f, hf⟩
    exact ⟨Nat.succ_pos _, c + f, hc.chain (hf.mono (G.levels_mono L h₁))⟩
  unique := by
    rintro n x y p q b A B hn hp hq hxp hxq ⟨_, c, hc'⟩ ⟨_, f, hf⟩
    exact hc.unique hl hp hq hxp hxq
      (hc'.mono (G.levels_mono L (by decide : 1 ≤ 3))) (hf.mono (G.levels_mono L hn))

end Chowla.CentralLift.Charts

end

open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift.Charts
variable {α ι : Type*} [Fintype ι] (G : Charts α ι)

/-- The maximal radius used in eleven moves, followed by covering and
regularity. The recursion has fixed length, independent of the number of lifts. -/
def moves (K : ℝ) : ℕ → ℝ
  | 0 => G.grow (startCost G.d K)
  | i + 1 => G.grow (G.grow (G.grow (G.grow (moves K i))))

/-- Radius after eleven moves and the two enlargements used in packing. -/
def last (K : ℝ) := G.grow (G.grow (G.moves K 11))
/-- Largest radius at which the chart estimates will be invoked. -/
def limit (K : ℝ) := G.grow (G.last K)
/-- Palette size available for the initial comparisons. -/
def colors (K : ℝ) := paletteSize ι (G.radius (startCost G.d K))
/-- Uniform color bound up to the final comparison radius. -/
def colorCap (K : ℝ) := paletteSize ι (G.radius (G.limit K))

/-- Common upper bound for the window, color, packing and movement counts. -/
def load (K : ℝ) : ℕ :=
  let L := G.limit K
  let R := G.last K
  let J := G.colorCap K
  let pack := 4 * (J * Chowla.Clusters.width L) * Chowla.Clusters.width (2 * R)
  let move := J * Chowla.Clusters.width (6 * R) * ((Chowla.Clusters.width R) ^ 2 +
    (Chowla.Clusters.width R) ^ 4)
  max (Chowla.Clusters.width L) (max J (max pack (max (2 * move) (4 * paletteSize ι (G.height L)))))

/-- Original-coordinate exclusion, before any exceptional labels are chosen. -/
def Excludes (K : ℝ) :=
  ∀ (x : α) (u : Hor ι), u ≠ 0 → (∀ i, |(u i : ℝ)| ≤ G.height (G.limit K)) →
    ∀ D : Coeff, ¬∀ t : ℝ, |t - G.h * G.X x| ≤ G.h →
      |G.test x u t - rightEval G.d D t| ≤ G.accuracy (G.limit K)

lemma long_wide {L : ℝ} (h : G.Long L) : G.Wide L := by
  have hq : 1 ≤ 2 * G.Q := by linarith [show 1 ≤ G.Q from G.pos.hQ]
  have hq' := zero_lt_one.trans_le hq
  have hc : 0 ≤ G.ceiling L := zero_le_one.trans ((le_max_left _ _).trans (G.jump_ge _))
  have he : 2 * G.radius L * (2 ^ G.n) ^ 2 ≤ 2 * G.accuracy L := by
    have hle : 2 * G.radius L ≤ blend G.K (G.ceiling L) :=
      (mul_le_mul_of_nonneg_left (G.jump_large (G.radius L)) (by norm_num)).trans
        (blend_ge G.kpos hc)
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans
      (by change G.accuracy L ≤ 2 * G.accuracy L; linarith [G.acc_nonneg L])
  unfold Wide
  rw [lt_div_iff₀ hq', mul_right_comm, ← pow_succ]
  apply lt_of_le_of_lt _ h
  exact mul_le_mul (pow_le_pow_right₀ hq (by decide : 2 + 1 ≤ 4))
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left he (zero_le_one.trans (Poly.interpolation_ge _))))
    (zero_le_one.trans (le_max_left _ _)) (by positivity)

variable {G} {K : ℝ}

theorem Excludes.clean (h : G.Excludes K) (hl : G.Long (G.limit K)) :
    ∃ bad : α → Finset ℕ, G.Clean (G.limit K) bad ∧
      ∀ x, (bad x).card ≤ 2 * paletteSize ι (G.height (G.limit K)) := by
  classical
  let L := G.limit K
  let A := (box (G.height L) (0 : ι → ℝ)).filter
    (fun u => u ≠ 0 ∧ ∀ i, |(u i : ℝ)| ≤ G.height L)
  have hU : 1 ≤ 2 * G.Q := by linarith [show 1 ≤ G.Q from G.pos.hQ]
  have hx (x : α) := Forbidden.finite (c := G.h * G.X x) (f := G.test x) G.pos.prime
    (fun p hp => (G.pos.band p hp).2) hU hl A
    (fun u hu => h x u (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2)
  choose bad hbad hsep using hx
  refine ⟨bad, ?_, fun x => (hbad x).trans (Nat.mul_le_mul_left _ ?_)⟩
  · intro x u hne hu
    exact hsep x u (mem_filter.mpr ⟨mem_box (fun i => by simpa using hu i), hne, hu⟩)
  exact (card_filter_le _ _).trans (box_card _ _).le

/-- Comparison system built from the charts at the prescribed radii. -/
def setup (G : Charts α ι) (K : ℝ) (hl : G.Long (G.limit K)) : Geometry α ι :=
  G.geometry (startCost G.d K) (G.limit K)
    ((by norm_num : (1 : ℝ) / 10 ≤ 1).trans (startCost_ge _ _)) (G.long_wide hl)

/-- Marking of the comparison system by its exceptional primes and separation data. -/
def marking (G : Charts α ι) (K : ℝ) (hl : G.Long (G.limit K)) (bad : α → Finset ℕ)
    (hc : G.Clean (G.limit K) bad) : Separation (G.setup K hl) :=
  separation ((by norm_num : (1 : ℝ) / 10 ≤ 1).trans (startCost_ge _ _)) (G.long_wide hl) hc hl

lemma moves_eq (hl : G.Long (G.limit K)) (i : ℕ) :
    (G.setup K hl).start.radii (G.setup K hl).start.initial i = G.moves K i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [System.radii_succ, ih]
    rfl

theorem fits (hl : G.Long (G.limit K)) (hN : 1 ≤ G.pos.N)
    (hbig : 2 ≤ G.pos.N ^ ((3 : ℝ) / 10000)) (hc : (G.load K : ℝ) ≤ G.pos.N ^ ((4 : ℝ) / 100))
    (he : G.Excludes K) : ∃ S : Separation (G.setup K hl), Fits S := by
  obtain ⟨bad, hclean, hbad⟩ := he.clean hl
  have hsmall := hc.trans (Real.rpow_le_rpow_of_exponent_le hN (show (4 : ℝ) / 100 ≤
    9 / 10 by norm_num))
  unfold load at hsmall hc
  simp only [Nat.cast_max, max_le_iff] at hsmall hc
  refine ⟨G.marking K hl bad hclean, hN, hbig, ?_, hc.1, ?_, ?_, ?_, ?_⟩
  · rw [moves_eq]
    exact le_rfl
  · exact hsmall.2.1
  · rw [moves_eq]
    exact hsmall.2.2.1
  · rw [moves_eq]
    have hm := hsmall.2.2.2.1
    rw [Nat.cast_mul, Nat.cast_ofNat] at hm
    exact hm
  intro x
  change ((bad x).card : ℝ) ≤ G.pos.N ^ ((9 : ℝ) / 10) / 2
  have hm := hsmall.2.2.2.2
  have hb : ((bad x).card : ℝ) ≤ ((2 * paletteSize ι (G.height (G.limit K)) : ℕ) : ℝ) :=
    Nat.cast_le.mpr
    (hbad x)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hm hb
  linarith

variable {E : Edges α} {Y : ℝ}

lemma frame_respects (hp : Positions E G.X G.P Y G.Q) (hz : G.pos.φ = 0) :
    G.pos.Respects E := by
  intro x y p q h
  refine ⟨(hp.labels h).1, (hp.labels h).2, (hp.loc h).trans (le_of_eq (by ring)), ?_⟩
  have hH := G.pos.hH
  apply Near.of_abs
  rw [hz]
  simp only [Pi.zero_apply, mul_zero, sub_zero, abs_zero]
  positivity

lemma Input.respects (hi : G.Input K E) (hl : G.Long (G.limit K)) (hK : 0 ≤ K)
    (hp : Positions E G.X G.P Y G.Q) (hz : G.pos.φ = 0) : (G.setup K hl).Respects E := by
  refine ⟨frame_respects hp hz, ?_⟩
  intro x y p q h
  obtain ⟨c, A, ⟨he⟩⟩ := hi h
  exact ⟨c, _, compare_input hK (hp.labels h).1 (hp.labels h).2 (hp.loc h) he⟩

end Chowla.CentralLift.Charts
