/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Counts
public import LeanPool.OrdinaryChowla.CentralLift.Cover
public import LeanPool.OrdinaryChowla.CentralLift.Retain
public import LeanPool.OrdinaryChowla.Lift.Median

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

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.System
variable {α ι : Type*} (F : System α ι) {E : Edges α} {p q r : ℕ} {C : ℝ}
variable {x y : α} {S : Finset (Pt α)}

variable [Fintype α]

lemma allowed_of_edge (he : F.Respects E) (hC : F.base ≤ C) (h : (p, q) ∈ E x y) :
    (x, y, p, q) ∈ F.allowed C :=
  F.mem_allowed.mpr ⟨(he.1 h).1, (he.1 h).2.1, F.D_mono (he.2 h) hC⟩

private def target (f : Pt α → α) (a : Pt α) : Pt α := (f a, a.2)
private def leg (f : Pt α → α) (a : Pt α) : Row α := (a.1, f a, a.2)

omit [Fintype α] in
private theorem leg_inj (f : Pt α → α) : Function.Injective (leg f) := by
  intro a b h
  exact Prod.ext (congrArg (fun z : Row α => z.1) h) (congrArg (fun z : Row α => z.2.2) h)

variable {f : Pt α → α}

omit [Fintype α] in
private theorem failed_of_missing (he : F.Respects E) (hC : F.base ≤ C)
    (hc : F.Cluster C S) (hf : ∀ a ∈ S, (p, q) ∈ E a.1 (f a))
    {a b : Pt α} (ha : a ∈ S) (hb : b ∈ S)
    (hbad : ¬F.D (F.grow C) (target f a) (target f b)) :
    F.Failed C p q (leg f a) (leg f b) :=
  ⟨F.D_mono (he.2 (hf a ha)) hC, F.D_mono (he.2 (hf b hb)) hC,
    hc.2 _ ha _ hb, hbad⟩

private theorem missing_first (he : F.Respects E) (hC : F.base ≤ C)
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

private theorem missing_second (he : F.Respects E) (hC : F.base ≤ C)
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
theorem move {k : ℕ} (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow C))
    (hxy : (p, q) ∈ E x y) (hg : F.Good C r k (x, y, p, q))
    (hc : F.Cluster C S) (hz : (x, r) ∈ S)
    (hL : 2 * F.occupancy < S.card) (h₁ : 4 * k ≤ S.card) (h₂ : 8 * (F.P.card * k) ≤ S.card ^ 2)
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
  obtain ⟨T, hT, hy, hsize, hpre⟩ := F.retain_image hs hc hz hL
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
theorem move_except {k : ℕ} (he : F.Respects E) (hC : F.base ≤ C)
    (hs : F.Small (F.grow C)) (hxy : (p, q) ∈ E x y)
    (hg : (x, y, p, q) ∉ F.exceptional C r k)
    (hc : F.Cluster C S) (hz : (x, r) ∈ S)
    (hL : 2 * F.occupancy < S.card) (h₁ : 4 * k ≤ S.card) (h₂ : 8 * (F.P.card * k) ≤ S.card ^ 2)
    (hmatch : ∀ a ∈ S, ∃ b, (p, q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y, r) ∈ T ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ∃ a, (a, v.2) ∈ S ∧ (p, q) ∈ E a v.1 := by
  classical
  have hgood : F.Good C r k (x, y, p, q) := by
    by_contra h
    exact hg (mem_filter.mpr ⟨F.allowed_of_edge he hC hxy, h⟩)
  exact F.move he hC hs hxy hgood hc hz hL h₁ h₂ hmatch

end Chowla.CentralLift.System

end

/-! ## Explicit powers with boundedly many horizontal colours -/

section

open Finset Chowla.Lift Chowla.Clusters
namespace Chowla.CentralLift.System

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : System α ι) {C : ℝ}

omit [DecidableEq α] in
/-- The threshold N^0.99 gives a cost O(N^0.02) per original vertex. -/
theorem covering_power (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (hN : 1 ≤ F.N)
    (hpack : (F.packConst C : ℝ) ≤ F.N ^ ((98 : ℝ) / 100))
    (ht : F.occupancy < F.threshold) :
    ∃ K bad, F.Covers C F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular C F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst C : ℝ) * Fintype.card α * F.N ^ ((2 : ℝ) / 100) := by
  classical
  have hp := zero_lt_one.trans_le hN
  have hk : F.N ^ ((198 : ℝ) / 100) ≤ (F.threshold : ℝ) ^ 2 := by
    rw [show (198 : ℝ) / 100 = 99 / 100 * (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hp.le]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have hwin : F.packConst C * F.P.card ≤ F.threshold ^ 2 := by
    have h : (F.packConst C : ℝ) * F.N ≤ (F.threshold : ℝ) ^ 2 := by
      apply (mul_le_mul_of_nonneg_right hpack hp.le).trans
      rw [show F.N ^ ((98 : ℝ) / 100) * F.N = F.N ^ ((198 : ℝ) / 100) by
        rw [show (198 : ℝ) / 100 = 98 / 100 + 1 by norm_num, Real.rpow_add hp, Real.rpow_one]]
      exact hk
    change (F.packConst C : ℝ) * (F.P.card : ℝ) ≤ (F.threshold : ℝ) ^ 2 at h
    exact_mod_cast h
  obtain ⟨K, bad, hK, hb, hr, hsize, he⟩ := F.covering hC hs ht hwin
  refine ⟨K, bad, hK, hb, hr, hsize, ?_⟩
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((198 : ℝ) / 100))
  apply (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
  rw [mul_assoc _ (F.N ^ ((2 : ℝ) / 100)), ← Real.rpow_add hp,
    show (2 : ℝ) / 100 + 198 / 100 = 2 by norm_num, Real.rpow_two]
  change (bad.card : ℝ) * (F.threshold : ℝ) ^ 2 ≤
    (F.packConst C : ℝ) * Fintype.card α * (F.P.card : ℝ) ^ 2
  exact_mod_cast he

omit [DecidableEq α] in
/-- Common exceptional set of size at most 2 moveConst(C)|A|N^1.05. -/
theorem exceptional_power {r : ℕ} (hr : r ∈ F.P) (hs : F.Small C) :
    ((F.exceptional C r F.cutoff).card : ℝ) ≤
      2 * (F.moveConst C : ℝ) * Fintype.card α * F.N ^ ((105 : ℝ) / 100) := by
  classical
  have h := F.pos.ge_one ⟨r, hr⟩
  have hp := zero_lt_one.trans_le h
  have ha : ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (F.moveConst C : ℝ) * Fintype.card α * F.N ^ 2 := by
    change ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (F.moveConst C : ℝ) * Fintype.card α * (F.P.card : ℝ) ^ 2
    exact_mod_cast F.exceptional_le hr hs F.cutoff
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((95 : ℝ) / 100))
  apply (mul_le_mul_of_nonneg_left (F.pos.cutoff_upper h) (Nat.cast_nonneg _)).trans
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
  refine ⟨(Nat.cast_le.mpr h.1).trans F.pos.cutoff_le, ?_⟩
  apply (Nat.cast_le.mpr h.2).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left F.pos.cutoff_le hn).trans
  apply le_of_eq
  rw [show (195 : ℝ) / 100 = 1 + 95 / 100 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one]

omit [DecidableEq α] in
/-- Movement at the stated 0.989 source exponent, retaining at least half. -/
theorem move_power {r p q : ℕ} {x y : α} {E : Edges α} {S : Finset (Pt α)}
    (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow C))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ) / 1000))
    (hwidth : (2 : ℝ) * F.occupancy < F.N ^ ((989 : ℝ) / 1000))
    (hxy : (p, q) ∈ E x y) (hg : (x, y, p, q) ∉ F.exceptional C r F.cutoff)
    (hc : F.Cluster C S) (hz : (x, r) ∈ S) (hm : F.N ^ ((989 : ℝ) / 1000) ≤ S.card)
    (hmatch : ∀ a ∈ S, ∃ b, (p, q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y, r) ∈ T ∧ S.card ≤ 2 * T.card ∧
      ∀ v ∈ T, ∃ a, (a, v.2) ∈ S ∧ (p, q) ∈ E a v.1 := by
  classical
  have hN := F.pos.ge_one ⟨p, (he.1 hxy).1⟩
  obtain ⟨h₁, h₂⟩ := F.pos.cutoff_comparison hN hbig hm
  have hL : 2 * F.occupancy < S.card := by exact_mod_cast hwidth.trans_le hm
  exact F.move_except he hC hs hxy hg hc hz hL h₁ h₂ hmatch

end Chowla.CentralLift.System

end

/-! ## Combining the covering with movement

The source points used in transport may lie in a larger covering
cluster. The conclusion records both this source subcluster and its
image, since they enter the root comparison at the last step.
-/

section

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι) {E : Edges α} {p q r : ℕ}
variable {x y : α} {C R ξ m : ℝ}

open Chowla.Clusters.Frame (useful mem_useful)

lemma cluster_relax {S : Finset (Pt α)} (h : F.Cluster C S) (hle : C ≤ R) :
    F.Cluster R S :=
  ⟨h.1, fun _ hu _ hv => F.D_mono (h.2 _ hu _ hv) hle⟩

/-- Radius after both enlargements in a propagation step. -/
def nextRadius (C : ℝ) := F.outer (F.outer C)

lemma le_nextRadius (hC : 0 ≤ C) : C ≤ F.nextRadius C :=
  (F.le_outer hC).trans (F.le_outer (hC.trans (F.le_outer hC)))

/-- Two large clusters at label `r` linked by edges with prime pair `(p,q)` and matching
labels. -/
def Matched (E : Edges α) (r p q : ℕ) (x y : α) (R m : ℝ) : Prop :=
  ∃ A B, F.Cluster R A ∧ F.Cluster R B ∧ (x, r) ∈ A ∧ (y, r) ∈ B ∧
    m ≤ (A.card : ℝ) ∧ m ≤ (B.card : ℝ) ∧
    ∀ v ∈ B, ∃ a, (a, v.2) ∈ A ∧ (p, q) ∈ E a v.1

variable [Fintype α] [DecidableEq α] {K : Finset (Finset (Pt α))}

omit [DecidableEq α] in
/-- A retained edge whose useful fraction is at least ξ transports a
cluster of size m to one of size at least ξm/2. -/
theorem step {S : Finset (Pt α)}
    (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow (F.outer C)))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ) / 1000))
    (hwidth : (2 : ℝ) * F.occupancy < F.N ^ ((989 : ℝ) / 1000))
    (hxy : (p, q) ∈ E x y) (hg : (x, y, p, q) ∉ F.exceptional (F.outer C) r F.cutoff)
    (hk : F.Covers C F.threshold K)
    (huse : ∀ T ∈ K, (x, r) ∈ T → ξ * T.card ≤ ((useful E p q T).card : ℝ))
    (hξ : 0 ≤ ξ) (hm : F.N ^ ((99 : ℝ) / 100) ≤ m)
    (hξm : F.N ^ ((989 : ℝ) / 1000) ≤ ξ * m)
    (hc : F.Cluster C S) (hz : (x, r) ∈ S) (hsize : m ≤ S.card) :
    F.Matched E r p q x y (F.nextRadius C) (ξ * m / 2) := by
  classical
  have hC' : 0 ≤ C := by linarith [F.base_ge]
  have hR := hC'.trans (F.le_outer hC')
  have hthr := F.pos.threshold_le.mpr (hm.trans hsize)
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

end Chowla.CentralLift.System

end

open Finset Chowla.Clusters Chowla.Clusters.Frame Chowla.Lift
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι)
variable {C σ θ ξ m : ℝ} {i j : ℕ}

/-- Radii obtained by iterating one full propagation step. -/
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

/-- Cardinality target after the indicated numbers of density and weak-loss steps. -/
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
  hC : F.base ≤ C
  hN : 1 ≤ F.N
  hbig : 2 ≤ F.N ^ ((3 : ℝ) / 10000)
  hsmall : F.Small (F.grow (F.outer (F.radii C 11)))
  hwidth : (2 : ℝ) * F.occupancy < F.N ^ ((989 : ℝ) / 1000)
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

end Chowla.CentralLift.System
