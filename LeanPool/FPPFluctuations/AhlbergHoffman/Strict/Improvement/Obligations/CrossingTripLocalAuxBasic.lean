/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpecAux

/-!
# Helpers for `crossingTrip_local`: reindexing the crossing vertex and the signed trip

Source: Part V, Lemma 4.1, (4.5) and Sections 4.1 and 4.2. Two walks whose records over a window of
levels agree up to a shift `κ` of
the occurrence coordinate (`WindowAgree`, from `CopyWindowLocalAuxBasic`) have the same integer
occurrences, shifted
by `κ`, at every level of the window (`WindowAgree.index_eq`), and the same signed excess between
any two occurrences
whose levels lie in the window (`WindowAgree.signedExcess_level`).

The canonical crossing vertex of `Core.Network` is the pair of least occurrence indices of two walks
with clocks within
`6r` of the crossing parameters and with a common vertex. `crossingIdx` is that choice on a pair of
walks; it commutes
with reindexing the two walks (`crossingIdx_shift`) as soon as the clock windows `[t - 6r, t + 6r]`
lie in the windows of
agreement.
-/

@[expose] public section

open Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal

namespace AhlbergHoffman.Strict.Improvement.CrossingTripLocal

variable {p q : ParametrizedWalk} {ω ω' : Config} {A B : ℝ} {κ : ℤ}

/-- An occurrence strictly below the level `B` lies strictly before the last occurrence at level
`B`.
-/
theorem lt_lastParameter_of_clock_lt (p : ParametrizedWalk) {u B : ℝ} (hu : p.val.2 u < B) :
    u < lastParameter p B :=
  lt_of_le_of_ne ((le_lastParameter_iff p B u).mpr hu.le) fun h => by
    rw [h, clock_lastParameter] at hu
    exact lt_irrefl _ hu

/-- Integer occurrences of the window of levels `[A, B]` of the first walk are matched, with shifted
index, by the
second walk: same vertex and same clock. -/
theorem agree_index_eq_left (h : WindowAgree p q ω ω' A B κ) {k : ℤ}
    (hk : A ≤ p.val.2 k ∧ p.val.2 k ≤ B) :
    q.val.1 (k + κ) = p.val.1 k ∧ q.val.2 ((k + κ : ℤ) : ℝ) = p.val.2 k := by
  have hk1 : cutParameter p A ≤ (k : ℝ) := (cutParameter_le_iff p A k).mpr hk.1
  have hk2 : (k : ℝ) ≤ lastParameter p B := (le_lastParameter_iff p B k).mpr hk.2
  refine ⟨h.vertex k (Finset.mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
  · simpa using Int.floor_mono hk1
  · simpa using Int.ceil_mono hk2
  · have := h.clock k ⟨hk1, hk2⟩
    push_cast
    exact this

/-- Integer occurrences matched by the shift, in the window of levels of either walk, agree in
vertex and clock.
-/
theorem agree_index_eq (h : WindowAgree p q ω ω' A B κ) {k : ℤ}
    (hk : (A ≤ p.val.2 k ∧ p.val.2 k ≤ B) ∨ (A ≤ q.val.2 ((k + κ : ℤ) : ℝ) ∧
        q.val.2 ((k + κ : ℤ) : ℝ) ≤ B))
    :
    q.val.1 (k + κ) = p.val.1 k ∧ q.val.2 ((k + κ : ℤ) : ℝ) = p.val.2 k := by
  rcases hk with hk | hk
  · exact agree_index_eq_left h hk
  · have := agree_index_eq_left h.symm hk
    rw [show k + κ + -κ = k by omega] at this
    exact ⟨this.1.symm, this.2.symm⟩

/-- The signed excess between two occurrences with levels in `[A, B)` is unchanged by the
reindexing.
-/
theorem agree_signedExcess_level (h : WindowAgree p q ω ω' A B κ) (hh : Plane →L[ℝ] ℝ) (n : ℕ+)
    {a b : ℝ} (ha : A ≤ p.val.2 a ∧ p.val.2 a < B) (hb : A ≤ p.val.2 b ∧ p.val.2 b < B) :
    signedExcess hh n ω' q (a + κ) (b + κ) = signedExcess hh n ω p a b := by
  have ha1 : cutParameter p A ≤ a := (cutParameter_le_iff p A a).mpr ha.1
  have hb1 : cutParameter p A ≤ b := (cutParameter_le_iff p A b).mpr hb.1
  have ha2 := lt_lastParameter_of_clock_lt p ha.2
  have hb2 := lt_lastParameter_of_clock_lt p hb.2
  unfold signedExcess
  by_cases hab : a ≤ b
  · rw [ite_eq_left (by linarith : a + (κ : ℝ) ≤ b + κ), ite_eq_left hab]
    exact h.forwardExcess_eq hh n ha1 hab hb2
  · rw [ite_eq_right (fun hc => hab (by linarith)), ite_eq_right hab]
    rw [h.forwardExcess_eq hh n hb1 (lt_of_not_ge hab).le ha2]

/-- `okB`: the occurrence `kB` of the second walk is at the vertex of the occurrence `kA` of the
first, with clock within
`6r` of `tB`. -/
def okB (pA pB : ParametrizedWalk) (tB r : ℝ) (kA kB : ℤ) : Prop :=
  pB.val.1 kB = pA.val.1 kA ∧ |pB.val.2 kB - tB| ≤ 6 * r

/-- `okA`: the clock of the occurrence `kA` of the first walk is within `6r` of `tA` and its vertex
is a matching
occurrence of the second. -/
def okA (pA pB : ParametrizedWalk) (tA tB r : ℝ) (kA : ℤ) : Prop :=
  |pA.val.2 kA - tA| ≤ 6 * r ∧ ∃ kB, okB pA pB tB r kA kB

open Classical in
/-- The canonical pair of occurrence indices of `crossingVertex` on a pair of walks. -/
noncomputable def crossingIdx (pA pB : ParametrizedWalk) (tA tB r : ℝ) : Option (ℤ × ℤ) :=
  if ∃ kA, okA pA pB tA tB r kA then
    some (sInf {k | okA pA pB tA tB r k}, sInf {k | okB pA pB tB r (sInf {k | okA pA pB tA tB r k})
    k})
  else none

/-- The occurrences chosen by `crossingIdx` have clocks within `6r` of the crossing parameters. -/
theorem crossingIdx_spec {pA pB : ParametrizedWalk} {tA tB r : ℝ} {a b : ℤ}
    (h : crossingIdx pA pB tA tB r = some (a, b)) :
    |pA.val.2 a - tA| ≤ 6 * r ∧ |pB.val.2 b - tB| ≤ 6 * r := by
  classical
  unfold crossingIdx at h
  split_ifs at h with hex
  · have hbA : BddBelow {k | okA pA pB tA tB r k} :=
      ((CrossingVertexSpecAux.finite_window pA tA (6 * r)).subset
        (t := {k | okA pA pB tA tB r k}) (fun _ hk => hk.1)).bddBelow
    have hAne : {k | okA pA pB tA tB r k}.Nonempty := hex
    have ha := Int.csInf_mem hAne hbA
    have hbB : BddBelow {k | okB pA pB tB r (sInf {k | okA pA pB tA tB r k}) k} :=
      ((CrossingVertexSpecAux.finite_window pB tB (6 * r)).subset
        (t := {k | okB pA pB tB r (sInf {k | okA pA pB tA tB r k}) k}) (fun _ hk => hk.2)).bddBelow
    have hBne : {k | okB pA pB tB r (sInf {k | okA pA pB tA tB r k}) k}.Nonempty := ha.2
    have hb := Int.csInf_mem hBne hbB
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj h)
    rw [← h1, ← h2]
    exact ⟨ha.1, hb.2⟩

section Shift

variable {pA pA' pB pB' : ParametrizedWalk} {tA tB r : ℝ} {κA κB : ℤ}

/-- Matching a vertex of the second walk with one of the first commutes with the reindexings. -/
theorem okB_shift
    (hA : ∀ k : ℤ, (|pA.val.2 k - tA| ≤ 6 * r ∨ |pA'.val.2 ((k + κA : ℤ) : ℝ) - tA| ≤ 6 * r) →
      pA'.val.1 (k + κA) = pA.val.1 k ∧ pA'.val.2 ((k + κA : ℤ) : ℝ) = pA.val.2 k)
    (hB : ∀ k : ℤ, (|pB.val.2 k - tB| ≤ 6 * r ∨ |pB'.val.2 ((k + κB : ℤ) : ℝ) - tB| ≤ 6 * r) →
      pB'.val.1 (k + κB) = pB.val.1 k ∧ pB'.val.2 ((k + κB : ℤ) : ℝ) = pB.val.2 k)
    {kA : ℤ} (hkA : |pA.val.2 kA - tA| ≤ 6 * r ∨ |pA'.val.2 ((kA + κA : ℤ) : ℝ) - tA| ≤ 6 *
        r) (kB : ℤ)
    :
    okB pA' pB' tB r (kA + κA) (kB + κB) ↔ okB pA pB tB r kA kB := by
  obtain ⟨hv, -⟩ := hA kA hkA
  unfold okB
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hvB, hcB⟩ := hB kB (Or.inr h2)
    exact ⟨by rw [← hvB, ← hv]; exact h1, by rw [← hcB]; exact h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨hvB, hcB⟩ := hB kB (Or.inl h2)
    exact ⟨by rw [hvB, hv]; exact h1, by rw [hcB]; exact h2⟩

/-- The condition selecting the first occurrence commutes with the reindexings. -/
theorem okA_shift
    (hA : ∀ k : ℤ, (|pA.val.2 k - tA| ≤ 6 * r ∨ |pA'.val.2 ((k + κA : ℤ) : ℝ) - tA| ≤ 6 * r) →
      pA'.val.1 (k + κA) = pA.val.1 k ∧ pA'.val.2 ((k + κA : ℤ) : ℝ) = pA.val.2 k)
    (hB : ∀ k : ℤ, (|pB.val.2 k - tB| ≤ 6 * r ∨ |pB'.val.2 ((k + κB : ℤ) : ℝ) - tB| ≤ 6 * r) →
      pB'.val.1 (k + κB) = pB.val.1 k ∧ pB'.val.2 ((k + κB : ℤ) : ℝ) = pB.val.2 k) (kA : ℤ) :
    okA pA' pB' tA tB r (kA + κA) ↔ okA pA pB tA tB r kA := by
  constructor
  · rintro ⟨hc, kB', hkB'⟩
    have hin : |pA.val.2 kA - tA| ≤ 6 * r ∨ |pA'.val.2 ((kA + κA : ℤ) : ℝ) - tA| ≤ 6 * r :=
        Or.inr hc
    refine ⟨by rw [← (hA kA hin).2]; exact hc, kB' - κB, ?_⟩
    exact (okB_shift hA hB hin (kB' - κB)).mp (by rwa [sub_add_cancel])
  · rintro ⟨hc, kB, hkB⟩
    have hin : |pA.val.2 kA - tA| ≤ 6 * r ∨ |pA'.val.2 ((kA + κA : ℤ) : ℝ) - tA| ≤ 6 * r :=
        Or.inl hc
    refine ⟨by rw [(hA kA hin).2]; exact hc, kB + κB, ?_⟩
    exact (okB_shift hA hB hin kB).mpr hkB

/-- The canonical crossing indices of two reindexed pairs of walks differ by the reindexings,
provided the clocks
within `6r` of the crossing parameters are matched by them. -/
theorem crossingIdx_shift
    (hA : ∀ k : ℤ, (|pA.val.2 k - tA| ≤ 6 * r ∨ |pA'.val.2 ((k + κA : ℤ) : ℝ) - tA| ≤ 6 * r) →
      pA'.val.1 (k + κA) = pA.val.1 k ∧ pA'.val.2 ((k + κA : ℤ) : ℝ) = pA.val.2 k)
    (hB : ∀ k : ℤ, (|pB.val.2 k - tB| ≤ 6 * r ∨ |pB'.val.2 ((k + κB : ℤ) : ℝ) - tB| ≤ 6 * r) →
      pB'.val.1 (k + κB) = pB.val.1 k ∧ pB'.val.2 ((k + κB : ℤ) : ℝ) = pB.val.2 k) :
    crossingIdx pA' pB' tA tB r =
      (crossingIdx pA pB tA tB r).map (fun k => (k.1 + κA, k.2 + κB)) := by
  classical
  by_cases hex : ∃ kA, okA pA pB tA tB r kA
  · have hex' : ∃ kA, okA pA' pB' tA tB r kA := by
      obtain ⟨k, hk⟩ := hex
      exact ⟨k + κA, (okA_shift hA hB k).mpr hk⟩
    have hbA : BddBelow {k | okA pA pB tA tB r k} :=
      ((CrossingVertexSpecAux.finite_window pA tA (6 * r)).subset
        (t := {k | okA pA pB tA tB r k}) (fun _ hk => hk.1)).bddBelow
    have hAne : {k | okA pA pB tA tB r k}.Nonempty := hex
    have ha := Int.csInf_mem hAne hbA
    have hleastA : IsLeast {k | okA pA' pB' tA tB r k} (sInf {k | okA pA pB tA tB r k} + κA) := by
      refine ⟨(okA_shift hA hB _).mpr ha, fun k hk => ?_⟩
      have hk' : okA pA pB tA tB r (k - κA) :=
        (okA_shift hA hB (k - κA)).mp (by rwa [sub_add_cancel])
      have := csInf_le hbA hk'
      omega
    have hbB : BddBelow {k | okB pA pB tB r (sInf {k | okA pA pB tA tB r k}) k} :=
      ((CrossingVertexSpecAux.finite_window pB tB (6 * r)).subset
        (t := {k | okB pA pB tB r (sInf {k | okA pA pB tA tB r k}) k}) (fun _ hk => hk.2)).bddBelow
    have hBne : {k | okB pA pB tB r (sInf {k | okA pA pB tA tB r k}) k}.Nonempty := ha.2
    have hb := Int.csInf_mem hBne hbB
    have hleastB : IsLeast {k | okB pA' pB' tB r (sInf {k | okA pA pB tA tB r k} + κA) k}
        (sInf {k | okB pA pB tB r (sInf {k | okA pA pB tA tB r k}) k} + κB) := by
      refine ⟨(okB_shift hA hB (Or.inl ha.1) _).mpr hb, fun k hk => ?_⟩
      have hk' : okB pA pB tB r (sInf {k | okA pA pB tA tB r k}) (k - κB) :=
        (okB_shift hA hB (Or.inl ha.1) (k - κB)).mp (by rwa [sub_add_cancel])
      have := csInf_le hbB hk'
      omega
    unfold crossingIdx
    rw [ite_eq_left hex', ite_eq_left hex, hleastA.csInf_eq, hleastB.csInf_eq]
    rfl
  · have hex' : ¬ ∃ kA, okA pA' pB' tA tB r kA := by
      rintro ⟨k, hk⟩
      exact hex ⟨k - κA, (okA_shift hA hB (k - κA)).mp (by rwa [sub_add_cancel])⟩
    unfold crossingIdx
    rw [ite_eq_right hex', ite_eq_right hex]
    rfl

end Shift

end AhlbergHoffman.Strict.Improvement.CrossingTripLocal
