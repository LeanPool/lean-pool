/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Clusters.Counts
public import LeanPool.OrdinaryChowla.Clusters.Cover
public import LeanPool.OrdinaryChowla.Clusters.Retain
public import LeanPool.OrdinaryChowla.Lift.Median
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Radii and size thresholds for one lifting round

The size at stage (i,j) allows i strong moves and j weak moves.
The seventh weak move checks an edge between reached vertices.
-/

@[expose] public section
noncomputable section

/-! ## Moving a cluster along a good edge

The movement conclusion retains the marked point, at least half the
input cardinality, and a genuine edge preimage for every retained point.
All geometric exceptions are determined before choosing the subgraph.
-/

section

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame
variable {α : Type*} (F : Frame α) {E : Edges α} {p q r : ℕ} {C : ℝ}
variable {x y : α} {S : Finset (Pt α)}

/-- Edges with the location and phase bounds used for the initial graph. -/
def Respects (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p, q) ∈ E x y → p ∈ F.P ∧ q ∈ F.P ∧ F.D (1 / 10) (x, p) (y, q)

lemma labelling (he : F.Respects E) : Labelling E F.P := by
  refine Labelling.of_location F.prime F.Qpos (fun p hp => (F.band p hp).1) F.sep
    (fun h => ⟨(he h).1, (he h).2.1⟩) ?_
  intro a b p q h
  apply (he h).2.2.1.trans
  exact le_of_eq (by ring)

variable [Fintype α]

lemma allowed_of_edge (he : F.Respects E) (hC : 1 / 10 ≤ C) (h : (p, q) ∈ E x y) :
    (x, y, p, q) ∈ F.allowed C :=
  F.mem_allowed.mpr ⟨(he h).1, (he h).2.1, F.D_mono (he h).2.2 hC⟩

private def target (f : Pt α → α) (a : Pt α) : Pt α := (f a, a.2)
private def leg (f : Pt α → α) (a : Pt α) : Row α := (a.1, f a, a.2)

omit [Fintype α] in
private theorem leg_inj (f : Pt α → α) : Function.Injective (leg f) := by
  intro a b h
  exact Prod.ext (congrArg (fun z : Row α => z.1) h) (congrArg (fun z : Row α => z.2.2) h)

variable {f : Pt α → α}

omit [Fintype α] in
private theorem failed_of_missing (he : F.Respects E) (hC : 1 / 10 ≤ C)
    (hc : F.Cluster C S) (hf : ∀ a ∈ S, (p, q) ∈ E a.1 (f a))
    {a b : Pt α} (ha : a ∈ S) (hb : b ∈ S)
    (hbad : ¬F.D (F.grow C) (target f a) (target f b)) :
    F.Failed C p q (leg f a) (leg f b) :=
  ⟨F.D_mono (he (hf a ha)).2.2 hC, F.D_mono (he (hf b hb)).2.2 hC,
    hc.2 _ ha _ hb, hbad⟩

private theorem missing_first (he : F.Respects E) (hC : 1 / 10 ≤ C)
    (hc : F.Cluster C S) (hz : (x, r) ∈ S) (hxy : (p, q) ∈ E x y)
    (hf : ∀ a ∈ S, (p, q) ∈ E a.1 (f a)) :
    (missing S (fun a b => F.D (F.grow C) (target f a) (target f b)) (x, r)).card ≤
      (F.first C r (x, y, p, q)).card := by
  classical
  have heq : f (x, r) = y := (F.labelling he).target (hf _ hz) hxy
  apply card_le_card_of_injOn (leg f) _ (leg_inj f).injOn
  rintro ⟨u, s⟩ hu
  obtain ⟨hu, hbad⟩ := mem_filter.mp hu
  have hfail := F.failed_of_missing he hC hc hf hz hu hbad
  change F.Failed C p q (x, f (x, r), r) (u, f (u, s), s) at hfail
  rw [heq] at hfail
  exact F.mem_first.mpr ⟨hc.1 _ hu, hfail⟩

private theorem missing_second (he : F.Respects E) (hC : 1 / 10 ≤ C)
    (hc : F.Cluster C S) (hz : (x, r) ∈ S)
    (hf : ∀ a ∈ S, (p, q) ∈ E a.1 (f a)) (y : α) :
    (missingPairs S (fun a b => F.D (F.grow C) (target f a) (target f b))).card ≤
      (F.second C r (x, y, p, q)).card := by
  classical
  apply card_le_card_of_injOn (fun z => (leg f z.1, leg f z.2))
  · rintro ⟨⟨a, s⟩, b, t⟩ h
    obtain ⟨h, hbad⟩ := mem_filter.mp h
    obtain ⟨ha, hb⟩ := mem_product.mp h
    exact F.mem_second.mpr ⟨hc.1 _ ha, hc.1 _ hb, hc.2 _ hz _ ha,
      F.failed_of_missing he hC hc hf ha hb hbad⟩
  · intro a _ b _ h
    exact Prod.ext (leg_inj f (congrArg Prod.fst h)) (leg_inj f (congrArg Prod.snd h))

variable [DecidableEq α]

omit [DecidableEq α] in
/-- The hypotheses on the source size give explicit finite versions of the
two negligible failure fractions and of the two-label requirement. -/
theorem move {k : ℕ} (he : F.Respects E) (hC : 1 / 10 ≤ C) (hs : F.Small (F.grow C))
    (hxy : (p, q) ∈ E x y) (hg : F.Good C r k (x, y, p, q))
    (hc : F.Cluster C S) (hz : (x, r) ∈ S)
    (hL : 2 * width C < S.card) (h₁ : 4 * k ≤ S.card) (h₂ : 8 * (F.P.card * k) ≤ S.card ^ 2)
    (hmatch : ∀ a ∈ S, ∃ b, (p, q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y, r) ∈ T ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ∃ a, (a, v.2) ∈ S ∧ (p, q) ∈ E a v.1 := by
  classical
  have htotal (a : Pt α) : ∃ b, a ∈ S → (p, q) ∈ E a.1 b := by
    by_cases ha : a ∈ S
    · obtain ⟨b, hb⟩ := hmatch a ha
      exact ⟨b, fun _ => hb⟩
    exact ⟨y, fun h => (ha h).elim⟩
  let f := fun a => Classical.choose (htotal a)
  have hf (a) : a ∈ S → (p, q) ∈ E a.1 (f a) := Classical.choose_spec (htotal a)
  have hi : Set.InjOn (target f) (S : Set (Pt α)) := by
    intro a ha b hb hab
    have hfb : f a = f b := congrArg Prod.fst hab
    have he' := hf a ha
    rw [hfb] at he'
    have hlabel := congrArg Prod.snd hab
    exact Prod.ext ((F.labelling he).source he' (hf b hb)) hlabel
  have h₁' := (Nat.mul_le_mul_left 4
    ((F.missing_first he hC hc hz hxy hf).trans hg.1)).trans h₁
  have h₂' := (Nat.mul_le_mul_left 8
    ((F.missing_second he hC hc hz hf y).trans hg.2)).trans h₂
  obtain ⟨T, hT, hy, hsize, hpre⟩ := F.retain_image (by linarith : 0 ≤ C) hs hc hz hL
    (target f) (fun _ _ => rfl) hi h₁' h₂'
  have hfix : target f (x, r) = (y, r) :=
    Prod.ext ((F.labelling he).target (hf _ hz) hxy) rfl
  rw [hfix] at hy
  refine ⟨T, hT, hy, hsize, ?_⟩
  intro v hv
  obtain ⟨a, ha, rfl⟩ := hpre v hv
  exact ⟨a.1, ha, hf a ha⟩

omit [DecidableEq α] in
/-- The exceptional set is uniform in the subgraph and in all choices of a
source cluster or of the target witnesses. -/
theorem move_except {k : ℕ} (he : F.Respects E) (hC : 1 / 10 ≤ C)
    (hs : F.Small (F.grow C)) (hxy : (p, q) ∈ E x y)
    (hg : (x, y, p, q) ∉ F.exceptional C r k)
    (hc : F.Cluster C S) (hz : (x, r) ∈ S)
    (hL : 2 * width C < S.card) (h₁ : 4 * k ≤ S.card) (h₂ : 8 * (F.P.card * k) ≤ S.card ^ 2)
    (hmatch : ∀ a ∈ S, ∃ b, (p, q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y, r) ∈ T ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ∃ a, (a, v.2) ∈ S ∧ (p, q) ∈ E a v.1 := by
  classical
  have hgood : F.Good C r k (x, y, p, q) := by
    by_contra h
    exact hg (mem_filter.mpr ⟨F.allowed_of_edge he hC hxy, h⟩)
  exact F.move he hC hs hxy hgood hc hz hL h₁ h₂ hmatch

end Chowla.Clusters.Frame

end

/-! ## Explicit exponents for covering and movement

The only largeness requirements are displayed as inequalities on Q,
H and N. The constants in the failures depend only on d and C.
-/

section

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ}

/-- The paper's condition H ≥ Q^(3d) suffices for the coprime argument
once Q^d exceeds a constant depending only on C and d. -/
theorem small_of_height (hH : F.Q ^ (3 * F.d) ≤ F.H)
    (hQ : 6 * ((2 : ℝ) ^ F.d) ^ 2 * C < F.Q ^ F.d) : F.Small C := by
  unfold Small
  have h := F.Qpos
  calc
    _ = ((F.Q ^ F.d) ^ 2 * (6 * ((2 : ℝ) ^ F.d) ^ 2 * C)) / F.H := by rw [mul_pow]; ring
    _ < _ := by
      rw [div_lt_iff₀ F.hH, one_mul]
      apply lt_of_lt_of_le _ hH
      refine (mul_lt_mul_of_pos_left hQ (by positivity : 0 < (F.Q ^ F.d) ^ 2)).trans_eq ?_
      rw [Nat.mul_comm, pow_mul]
      ring

/-- Number of prime labels as a real scalar. -/
def N : ℝ := F.P.card

/-- Minimum count used in the large case of the propagation argument. -/
def threshold : ℕ := ⌈F.N ^ ((99 : ℝ) / 100)⌉₊
/-- Upper cutoff for the small case of the propagation argument. -/
def cutoff : ℕ := ⌊F.N ^ ((95 : ℝ) / 100)⌋₊

lemma ge_one (h : F.P.Nonempty) : 1 ≤ F.N := by
  have he : 1 ≤ F.P.card := card_pos.mpr h
  unfold N
  exact_mod_cast he

lemma threshold_le {m : ℕ} : F.threshold ≤ m ↔ F.N ^ ((99 : ℝ) / 100) ≤ m :=
  Nat.ceil_le

lemma cutoff_le : (F.cutoff : ℝ) ≤ F.N ^ ((95 : ℝ) / 100) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma cutoff_upper (h : 1 ≤ F.N) : F.N ^ ((95 : ℝ) / 100) ≤ 2 * F.cutoff := by
  have hu : F.N ^ ((95 : ℝ) / 100) < (F.cutoff : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 1 ≤ F.N ^ ((95 : ℝ) / 100) := Real.one_le_rpow h (by norm_num)
  have hpos : 1 ≤ F.cutoff := by
    simpa only [cutoff, Nat.floor_one] using Nat.floor_mono hlo
  have hpos' : (1 : ℝ) ≤ F.cutoff := by exact_mod_cast hpos
  linarith

lemma cutoff_comparison {m : ℕ} (h : 1 ≤ F.N) (hbig : 8 ≤ F.N ^ ((28 : ℝ) / 1000))
    (hm : F.N ^ ((989 : ℝ) / 1000) ≤ (m : ℝ)) :
    4 * F.cutoff ≤ m ∧ 8 * (F.P.card * F.cutoff) ≤ m ^ 2 := by
  have hpos := zero_lt_one.trans_le h
  have hN := hpos.le
  constructor
  · have h4 : (4 : ℝ) ≤ F.N ^ ((39 : ℝ) / 1000) :=
      (by norm_num : (4 : ℝ) ≤ 8).trans (hbig.trans
        (Real.rpow_le_rpow_of_exponent_le h (by norm_num)))
    have h1 : (4 : ℝ) * F.cutoff ≤ m := by
      apply (mul_le_mul h4 F.cutoff_le (Nat.cast_nonneg _) (by positivity)).trans
      rw [← Real.rpow_add hpos, show (39 : ℝ) / 1000 + 95 / 100 = 989 / 1000 by norm_num]
      exact hm
    exact_mod_cast h1
  · have h2 : (8 : ℝ) * (F.N * F.cutoff) ≤ (m : ℝ) ^ 2 := by
      refine (mul_le_mul hbig (mul_le_mul_of_nonneg_left F.cutoff_le hN)
        (by positivity) (by positivity)).trans ?_
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hm 2)
      rw [← Real.rpow_mul_natCast hN,
        show F.N * F.N ^ ((95 : ℝ) / 100) = F.N ^ (1 + (95 : ℝ) / 100) by
          rw [Real.rpow_add hpos, Real.rpow_one], ← Real.rpow_add hpos]
      norm_num
    unfold N at h2
    exact_mod_cast h2

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem covering_power (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (hN : 1 ≤ F.N)
    (hm : (F.packConst C : ℝ) ≤ F.N ^ ((96 : ℝ) / 100))
    (ht : (2 : ℝ) * width C ≤ F.N ^ ((99 : ℝ) / 100)) :
    ∃ K bad, F.Covers C F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular C F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst C : ℝ) * Fintype.card α * F.N ^ ((4 : ℝ) / 100) := by
  classical
  have hp := zero_lt_one.trans_le hN
  have hn : 0 < F.P.card := Nat.cast_pos.mp hp
  let η := F.N ^ ((-1 : ℝ) / 100)
  have hη : 0 < η := Real.rpow_pos_of_pos hp _
  have hcut : η * F.P.card ≤ (F.threshold : ℝ) := by
    change η * F.N ≤ _
    unfold η
    rw [show F.N ^ ((-1 : ℝ) / 100) * F.N = F.N ^ ((99 : ℝ) / 100) by
      rw [show (99 : ℝ) / 100 = -1 / 100 + 1 by norm_num, Real.rpow_add hp, Real.rpow_one]]
    exact Nat.le_ceil _
  have hM : (F.packConst C : ℝ) ≤ η ^ 4 * F.P.card := by
    change _ ≤ η ^ 4 * F.N
    unfold η
    rw [← Real.rpow_mul_natCast hp.le]
    apply hm.trans_eq
    rw [show (96 : ℝ) / 100 = (-1 / 100) * (↑(4 : ℕ) : ℝ) + 1 by norm_num,
      Real.rpow_add hp, Real.rpow_one]
  have ht' : 2 * width C ≤ F.threshold := by
    have h' : (2 : ℝ) * width C ≤ F.threshold := ht.trans (Nat.le_ceil _)
    exact_mod_cast h'
  obtain ⟨K, bad, hK, hb, hr, hsize, he⟩ := F.covering_relative hC hs hη hn hM ht' hcut
  refine ⟨K, bad, hK, hb, hr, hsize, he.trans_eq ?_⟩
  unfold η
  rw [div_eq_mul_inv, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg hp.le]
  norm_num

omit [DecidableEq α] in
/-- Common exceptional set of size at most 2 moveConst(C)|A|N^1.05. -/
theorem exceptional_power {r : ℕ} (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    ((F.exceptional C r F.cutoff).card : ℝ) ≤
      2 * (moveConst C : ℝ) * Fintype.card α * F.N ^ ((105 : ℝ) / 100) := by
  classical
  have h := F.ge_one ⟨r, hr⟩
  have hp := zero_lt_one.trans_le h
  have ha : ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (moveConst C : ℝ) * Fintype.card α * F.N ^ 2 := by
    unfold N
    exact_mod_cast F.exceptional_le hr hs hC F.cutoff
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((95 : ℝ) / 100))
  apply (mul_le_mul_of_nonneg_left (F.cutoff_upper h) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm _ (2 : ℝ)]
  apply (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)).trans
  rw [mul_assoc _ (F.N ^ ((105 : ℝ) / 100)), ← Real.rpow_add hp,
    show (105 : ℝ) / 100 + 95 / 100 = 2 by norm_num, Real.rpow_two]
  exact le_of_eq (by ring)

omit [DecidableEq α] in
theorem good_power {e : Arc α} {r : ℕ} (h : F.Good C r F.cutoff e) :
    ((F.first C r e).card : ℝ) ≤ F.N ^ ((95 : ℝ) / 100) ∧
    ((F.second C r e).card : ℝ) ≤ F.N ^ ((195 : ℝ) / 100) := by
  have hn : 0 ≤ F.N := Nat.cast_nonneg _
  refine ⟨(Nat.cast_le.mpr h.1).trans F.cutoff_le, ?_⟩
  apply (Nat.cast_le.mpr h.2).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left F.cutoff_le hn).trans
  apply le_of_eq
  rw [show (195 : ℝ) / 100 = 1 + 95 / 100 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one]

omit [DecidableEq α] in
/-- Movement at the stated 0.989 source exponent, retaining at least half. -/
theorem move_power {r p q : ℕ} {x y : α} {E : Edges α} {S : Finset (Pt α)}
    (he : F.Respects E) (hC : 1 / 10 ≤ C) (hs : F.Small (F.grow C))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ) / 1000))
    (hwidth : (2 : ℝ) * width C < F.N ^ ((989 : ℝ) / 1000))
    (hxy : (p, q) ∈ E x y) (hg : (x, y, p, q) ∉ F.exceptional C r F.cutoff)
    (hc : F.Cluster C S) (hz : (x, r) ∈ S) (hm : F.N ^ ((989 : ℝ) / 1000) ≤ S.card)
    (hmatch : ∀ a ∈ S, ∃ b, (p, q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y, r) ∈ T ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ∃ a, (a, v.2) ∈ S ∧ (p, q) ∈ E a v.1 := by
  classical
  have hN := F.ge_one ⟨p, (he hxy).1⟩
  obtain ⟨h₁, h₂⟩ := F.cutoff_comparison hN hbig hm
  have hL : 2 * width C < S.card := by exact_mod_cast hwidth.trans_le hm
  exact F.move_except he hC hs hxy hg hc hz hL h₁ h₂ hmatch

end Chowla.Clusters.Frame

end

/-! ## Combining the covering with movement

The source points used in transport may lie in a larger covering
cluster. The conclusion records both this source subcluster and its
image, since they enter the root comparison at the last step.
-/

section

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {E : Edges α} {p q r : ℕ}
variable {x y : α} {C R ξ m : ℝ}

open scoped Classical in
/-- Points whose first coordinate admits an outgoing edge labelled `(p, q)`. -/
def useful (E : Edges α) (p q : ℕ) (S : Finset (Pt α)) :=
  S.filter fun a => ∃ b, (p, q) ∈ E a.1 b

open scoped Classical in
@[simp] lemma mem_useful {a : Pt α} {S : Finset (Pt α)} :
    a ∈ useful E p q S ↔ a ∈ S ∧ ∃ b, (p, q) ∈ E a.1 b := mem_filter

lemma cluster_relax {S : Finset (Pt α)} (h : F.Cluster C S) (hle : C ≤ R) :
    F.Cluster R S :=
  ⟨h.1, fun _ hu _ hv => F.D_mono (h.2 _ hu _ hv) hle⟩

/-- Radius after two successive enlargements. -/
def nextRadius (C : ℝ) := F.outer (F.outer C)

lemma le_nextRadius (hC : 0 ≤ C) : C ≤ F.nextRadius C :=
  (F.le_outer hC).trans (F.le_outer (hC.trans (F.le_outer hC)))

/-- Large clusters around the two marked points with an incoming edge at every tag in the
second cluster. -/
def Matched (E : Edges α) (r p q : ℕ) (x y : α) (R m : ℝ) : Prop :=
  ∃ A B, F.Cluster R A ∧ F.Cluster R B ∧ (x, r) ∈ A ∧ (y, r) ∈ B ∧
    m ≤ (A.card : ℝ) ∧ m ≤ (B.card : ℝ) ∧
    ∀ v ∈ B, ∃ a, (a, v.2) ∈ A ∧ (p, q) ∈ E a v.1

variable [Fintype α] [DecidableEq α] {K : Finset (Finset (Pt α))}

omit [DecidableEq α] in
/-- A retained edge whose useful fraction is at least ξ transports a
cluster of size m to one of size at least ξm/2. -/
theorem step {S : Finset (Pt α)}
    (he : F.Respects E) (hC : 1 / 10 ≤ C) (hs : F.Small (F.grow (F.outer C)))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ) / 1000))
    (hwidth : (2 : ℝ) * width (F.outer C) < F.N ^ ((989 : ℝ) / 1000))
    (hxy : (p, q) ∈ E x y) (hg : (x, y, p, q) ∉ F.exceptional (F.outer C) r F.cutoff)
    (hk : F.Covers C F.threshold K)
    (huse : ∀ T ∈ K, (x, r) ∈ T → ξ * T.card ≤ ((useful E p q T).card : ℝ))
    (hξ : 0 ≤ ξ) (hm : F.N ^ ((99 : ℝ) / 100) ≤ m)
    (hξm : F.N ^ ((989 : ℝ) / 1000) ≤ ξ * m)
    (hc : F.Cluster C S) (hz : (x, r) ∈ S) (hsize : m ≤ S.card) :
    F.Matched E r p q x y (F.nextRadius C) (ξ * m / 2) := by
  classical
  have hC' : 0 ≤ C := by linarith
  have hR := hC'.trans (F.le_outer hC')
  have hthr := F.threshold_le.mpr (hm.trans hsize)
  obtain ⟨T, hT, hxt, hst⟩ := hk.2 S hc hthr _ hz
  let A := useful E p q T
  have hA := F.cluster_mono (hk.1 _ hT) (show A ⊆ T from fun _ ha => (mem_useful.mp ha).1)
  have hxA : (x, r) ∈ A := mem_useful.mpr ⟨hxt, y, hxy⟩
  have hsizeA : ξ * m ≤ (A.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (hsize.trans (Nat.cast_le.mpr hst)) hξ).trans (huse T hT hxt)
  obtain ⟨B, hB, hyB, hsizeB, hpre⟩ := F.move_power he (hC.trans (F.le_outer hC')) hs
    hbig hwidth hxy hg hA hxA (hξm.trans hsizeA) (fun _ ha => (mem_useful.mp ha).2)
  have hsizeB' : (A.card : ℝ) ≤ 2 * B.card := by exact_mod_cast hsizeB
  exact ⟨A, B, F.cluster_relax hA (F.le_outer hR), hB, hxA, hyB,
    by linarith [Nat.cast_nonneg (α := ℝ) A.card], by linarith, hpre⟩

end Chowla.Clusters.Frame

end

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α)
variable {C σ θ ξ m : ℝ} {i j : ℕ}

/-- Successive cluster radii starting at `C`. -/
def radii (C : ℝ) : ℕ → ℝ
  | 0 => C
  | i + 1 => F.nextRadius (radii C i)

@[simp] lemma radii_zero (C : ℝ) : F.radii C 0 = C := rfl

lemma radii_succ (C : ℝ) (i : ℕ) : F.radii C (i + 1) = F.nextRadius (F.radii C i) := rfl

lemma radii_ge (hC : 0 ≤ C) (i : ℕ) : C ≤ F.radii C i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (F.le_nextRadius (hC.trans ih))

lemma radii_mono (hC : 0 ≤ C) : Monotone (F.radii C) :=
  monotone_nat_of_le_succ fun i => F.le_nextRadius (hC.trans (F.radii_ge hC i))

lemma grow_mono {R : ℝ} (h : C ≤ R) : F.grow C ≤ F.grow R :=
  mul_le_mul_of_nonneg_left h (by positivity)

lemma outer_mono {R : ℝ} (h : C ≤ R) : F.outer C ≤ F.outer R :=
  F.grow_mono (F.grow_mono h)

/-- Power saving used in a weak propagation step. -/
def weak : ℝ := F.N ^ ((-1 : ℝ) / 10000)

/-- Lower bound on cluster size after `i` steps of the first kind and `j` weak steps. -/
def size (σ θ : ℝ) (i j : ℕ) : ℝ := σ * F.N * (θ / 2) ^ i * (F.weak / 2) ^ j

@[simp] lemma size_zero (σ θ : ℝ) : F.size σ θ 0 0 = σ * F.N := by simp [size]

lemma size_strong (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ (i + 1) j = θ * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

lemma size_weak (σ θ : ℝ) (i j : ℕ) :
    F.size σ θ i (j + 1) = F.weak * F.size σ θ i j / 2 := by unfold size; rw [pow_succ]; ring

/-- The chosen prime label at x lies in a sufficiently large cluster. -/
def reached (r : ℕ) (C m : ℝ) (x : α) : Prop :=
  ∃ S, F.Cluster C S ∧ (x, r) ∈ S ∧ m ≤ (S.card : ℝ)

/-- Simultaneous numeric hypotheses at one terminal radius. -/
structure Ready (C σ θ : ℝ) : Prop where
  hC : 1 / 10 ≤ C
  hN : 1 ≤ F.N
  hbig : 2 ≤ F.N ^ ((3 : ℝ) / 10000)
  hsmall : F.Small (F.grow (F.outer (F.radii C 11)))
  hwidth : (2 : ℝ) * width (F.outer (F.radii C 11)) < F.N ^ ((989 : ℝ) / 1000)
  hσ : F.weak ≤ σ
  hθ : F.weak ≤ θ
  upper : θ ≤ 1

variable [Fintype α] [DecidableEq α]

/-- The two movement conditions on retained edges at a single radius. -/
def Gate (E E' : Edges α) (V : Finset α) (r : ℕ) (ξ C : ℝ) : Prop :=
  ∃ K, F.Covers C F.threshold K ∧
    ∀ ⦃x y p q⦄, x ∈ V → y ∈ V → (p, q) ∈ E' x y →
      (p, q) ∈ E x y ∧ (x, y, p, q) ∉ F.exceptional (F.outer C) r F.cutoff ∧
      ∀ S ∈ K, (x, r) ∈ S → ξ * S.card ≤ ((useful E p q S).card : ℝ)

end Chowla.Clusters.Frame
