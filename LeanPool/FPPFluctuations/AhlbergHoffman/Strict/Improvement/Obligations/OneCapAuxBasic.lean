/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Cap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceClip
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Int.Interval

/-!
# Deterministic helper lemmas for `oneCap`

Source: Part V, Proposition 8.4 and Section 8.4. Three generic ingredients of the proof of
Proposition 8.4.

* `sum_residues`: over `q_s` consecutive columns, the residues `(k - 8000 i) mod q_s` run through
all classes
  (`gcd(q_s, 8000) = 1`), so the period means of the observations average to the phase average.
* `cap_sum_bound`: the family clipping inequality (`pieceClip`) applied to the regular retained
pieces; the
  empty sums of the irregular pieces are not summed at all, their negative costs are bounded by the
  tail field.
* `column_sum`: the sum of the observations over the columns of the retained pieces, rewritten piece
by piece.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.OneCapAux

open Finset AhlbergHoffman.Strict.Improvement

/-- The sum over a list `(List.range n).map f` is the sum over `Finset.range n`. -/
theorem list_range_map_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ ν ∈ Finset.range n, f ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The sum over the filtered list `range m` is the sum over the filtered finset. -/
theorem list_filter_range_map_sum {M : Type*} [AddCommMonoid M] (p : ℕ → Prop) [DecidablePred p]
    (g : ℕ → M) (m : ℕ) :
    ((((List.range m).filter (fun i => decide (p i))).map g).sum) =
      ∑ i ∈ (Finset.range m).filter p, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.range_add_one, Finset.filter_insert]
    by_cases hp : p m
    · simp [hp, Finset.sum_insert, Finset.mem_filter, add_comm]
    · simp [hp]

/-- The residues of `k - 8000 i`, over `q_s` consecutive integers `i`, are all the classes modulo
`q_s`.
-/
theorem sum_residues {M : Type*} [AddCommMonoid M] (qs : ℕ) (hq : qs % 8000 = 1) (m : ℤ →
  M) (i₀ k : ℤ) :
    ∑ i ∈ Finset.Ico i₀ (i₀ + (qs : ℤ)), m ((k - 8000 * i) % (qs : ℤ)) =
      ∑ h ∈ Finset.range qs, m (h : ℤ) := by
  have hqpos : 0 < qs := by
    rcases Nat.eq_zero_or_pos qs with h | h
    · subst h; simp at hq
    · exact h
  have hqZ : (0 : ℤ) < qs := by exact_mod_cast hqpos
  have hcop : Nat.Coprime qs 8000 := by
    have : Nat.gcd qs 8000 = Nat.gcd (qs % 8000) 8000 := by rw [Nat.gcd_comm, Nat.gcd_rec]
    rw [Nat.Coprime, this, hq]; simp
  let φ : ℤ → ℕ := fun i => ((k - 8000 * i) % (qs : ℤ)).toNat
  have hφ : ∀ i, ((φ i : ℕ) : ℤ) = (k - 8000 * i) % (qs : ℤ) := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqZ.ne')
  have hmaps : ∀ i ∈ Finset.Ico i₀ (i₀ + (qs : ℤ)), φ i ∈ Finset.range qs := by
    intro i _
    rw [Finset.mem_range]
    have h1 := Int.emod_lt_of_pos (k - 8000 * i) hqZ
    have h2 := hφ i
    omega
  have hinj : Set.InjOn φ (Finset.Ico i₀ (i₀ + (qs : ℤ)) : Set ℤ) := by
    intro i hi i' hi' hii
    simp only [Finset.coe_Ico, Set.mem_Ico] at hi hi'
    have h1 : (k - 8000 * i) % (qs : ℤ) = (k - 8000 * i') % (qs : ℤ) := by
      rw [← hφ i, ← hφ i', hii]
    have h2 : (qs : ℤ) ∣ 8000 * (i - i') := by
      have h3 : (k - 8000 * i') - (k - 8000 * i) = 8000 * (i - i') := by ring
      rw [← h3]
      exact Int.modEq_iff_dvd.1 h1
    have hcopZ : IsCoprime (qs : ℤ) 8000 := by
      have := Nat.isCoprime_iff_coprime.2 hcop
      simpa using this
    have h4 : (qs : ℤ) ∣ i - i' := hcopZ.dvd_of_dvd_mul_left h2
    obtain ⟨c, hc⟩ := h4
    have hc0 : c = 0 := by
      by_contra hne
      have : (qs : ℤ) ≤ |i - i'| := by
        rw [hc, abs_mul, abs_of_pos hqZ]
        exact le_mul_of_one_le_right hqZ.le (Int.one_le_abs hne)
      have h5 : |i - i'| < (qs : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      omega
    rw [hc0] at hc
    omega
  have himg : (Finset.Ico i₀ (i₀ + (qs : ℤ))).image φ = Finset.range qs := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
      exact hmaps i hi
    · rw [Finset.card_image_of_injOn hinj]
      simp
  rw [← himg, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hφ i]


/-- A number is at most the threshold plus its tail. -/
theorem le_add_tail {T y : ℝ} (hT : 0 ≤ T) : y ≤ T + (if T < y then y else 0) := by
  split_ifs with h <;> linarith

/-- The cap sum over the regular retained pieces (Part V, (8.20)): the family clipping inequality of
`pieceClip` applied to the regular pieces `A \ I`, together with the lower bound `-y i ≤
  cost i` for the
irregular ones, whose negative costs are charged to the threshold `T` and to the tail. -/
theorem cap_sum_bound (Q T : ℝ) (J q : ℕ) (hJ : 1 ≤ J) (hT : 0 ≤ T) (hQ : (q : ℝ) + 1 ≤ Q)
    (A I : Finset ℕ) (hIA : I ⊆ A) (qq v : ℕ → ℕ) (kk : ℕ → ℤ) (X : ℤ → ℤ → ℝ) (cost y : ℕ → ℝ)
    (hq : ∀ i ∈ A \ I, qq i ≤ q)
    (hsum : ∀ i ∈ A \ I, ∑ ν ∈ Finset.range (qq i), X ((v i + ν : ℕ) : ℤ) (kk i) ≤ cost i)
    (hy : ∀ i ∈ A, 0 ≤ y i ∧ -y i ≤ cost i) :
    ∑ i ∈ A \ I, ∑ ν ∈ Finset.range (qq i), capWeight Q T J (X ((v i + ν : ℕ) : ℤ) (kk i)) ≤
      ∑ i ∈ A, cost i + T * (I.card : ℝ) + ∑ i ∈ A, (if T < y i then y i else 0) := by
  classical
  have hclip := (pieceClip Q T J q hJ hT hQ).2 (A \ I) ∅
    (fun i => (List.range (qq i)).map (fun ν => X ((v i + ν : ℕ) : ℤ) (kk i))) cost y
    (Finset.empty_subset _)
    (fun i hi => by
      refine ⟨by simpa using hq i hi, ?_, (hy i (Finset.sdiff_subset hi)).1,
        (hy i (Finset.sdiff_subset hi)).2⟩
      rw [list_range_map_sum]
      exact hsum i hi)
    (fun i hi => by simp at hi)
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hclip
  have h1 : ∀ i ∈ A \ I, (((List.range (qq i)).map (fun ν => X ((v i + ν : ℕ) : ℤ) (kk i))).map
      (capWeight Q T J)).sum = ∑ ν ∈ Finset.range (qq i), capWeight Q T J (X ((v i + ν : ℕ) : ℤ) (kk
      i)) := by
    intro i _
    rw [List.map_map, list_range_map_sum]; rfl
  rw [Finset.sum_congr rfl h1] at hclip
  have hsd : ∑ i ∈ A \ I, cost i + ∑ i ∈ I, cost i = ∑ i ∈ A, cost i := Finset.sum_sdiff hIA
  have hsd2 : ∑ i ∈ A \ I, (if T < y i then y i else 0) + ∑ i ∈ I, (if T < y i then y i else 0) =
      ∑ i ∈ A, (if T < y i then y i else 0) := Finset.sum_sdiff hIA
  have hI : -∑ i ∈ I, cost i ≤ T * (I.card : ℝ) + ∑ i ∈ I, (if T < y i then y i else 0) := by
    have : ∀ i ∈ I, -cost i ≤ T + (if T < y i then y i else 0) := fun i hi => by
      have h1 := (hy i (hIA hi)).2
      have h2 := le_add_tail (y := y i) hT
      linarith
    calc -∑ i ∈ I, cost i = ∑ i ∈ I, -cost i := by rw [Finset.sum_neg_distrib]
      _ ≤ ∑ i ∈ I, (T + (if T < y i then y i else 0)) := Finset.sum_le_sum this
      _ = T * (I.card : ℝ) + ∑ i ∈ I, (if T < y i then y i else 0) := by
        rw [Finset.sum_add_distrib]; simp [mul_comm]
  have htail : 0 ≤ ∑ i ∈ I, (if T < y i then y i else 0) :=
    Finset.sum_nonneg fun i hi => by split_ifs with h
                                     · exact (hy i (hIA hi)).1
                                     · exact le_rfl
  linarith


/-- The union of the column blocks of the retained pieces is contained in `range jn`. -/
theorem biUnion_subset_range (jn : ℕ) (A : Finset ℕ) (v qq : ℕ → ℕ)
    (hrow : ∀ i ∈ A, ∀ ν < qq i, v i + ν < jn) :
    A.biUnion (fun i => Finset.Ico (v i) (v i + qq i)) ⊆ Finset.range jn := by
  intro c hc
  obtain ⟨i, hi, hci⟩ := Finset.mem_biUnion.1 hc
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hci
  have := hrow i hi (c - v i) (by omega)
  rw [Finset.mem_range]
  omega

/-- The cardinality of the union of the column blocks of the retained pieces. -/
theorem card_biUnion (A : Finset ℕ) (v qq : ℕ → ℕ)
    (hdisj : ∀ i ∈ A, ∀ i' ∈ A, i < i' → v i + qq i ≤ v i') :
    (A.biUnion (fun i => Finset.Ico (v i) (v i + qq i))).card = ∑ i ∈ A, qq i := by
  rw [Finset.card_biUnion]
  · simp
  · intro i hi i' hi' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    rw [Finset.mem_Ico] at hc hc'
    rcases lt_or_gt_of_ne hne with h | h
    · have := hdisj i hi i' hi' h; omega
    · have := hdisj i' hi' i hi h; omega

/-- The observation sum over the columns of the retained pieces, piece by piece (Part V, Section
8.4).
-/
theorem column_sum (jn : ℕ) (A : Finset ℕ) (v qq : ℕ → ℕ) (rows : ℕ → ℤ) (kk : ℕ → ℤ) (Wf : ℤ → ℤ →
ℝ)
    (mbar : ℝ) (hrow : ∀ i ∈ A, ∀ ν < qq i, v i + ν < jn ∧ rows (v i + ν) = kk i)
    (hdisj : ∀ i ∈ A, ∀ i' ∈ A, i < i' → v i + qq i ≤ v i') :
    ∑ c ∈ Finset.range jn \ (Finset.range jn \ A.biUnion (fun i => Finset.Ico (v i) (v i + qq i))),
        (Wf (c : ℤ) (rows c) - mbar) =
      ∑ i ∈ A, ∑ ν ∈ Finset.range (qq i), Wf ((v i + ν : ℕ) : ℤ) (kk i) -
        mbar * ((∑ i ∈ A, qq i : ℕ) : ℝ) := by
  classical
  rw [Finset.sdiff_sdiff_eq_self (biUnion_subset_range jn A v qq fun i hi ν hν => (hrow i hi ν
  hν).1)]
  rw [Finset.sum_biUnion]
  · have h1 : ∀ i ∈ A, ∑ c ∈ Finset.Ico (v i) (v i + qq i), (Wf (c : ℤ) (rows c) - mbar) =
        ∑ ν ∈ Finset.range (qq i), Wf ((v i + ν : ℕ) : ℤ) (kk i) - mbar * (qq i : ℝ) := by
      intro i hi
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun ν hν => ?_
      rw [(hrow i hi ν (Finset.mem_range.1 hν)).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    rfl
  · intro i hi i' hi' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    rw [Finset.mem_Ico] at hc hc'
    rcases lt_or_gt_of_ne hne with h | h
    · have := hdisj i hi i' hi' h; omega
    · have := hdisj i' hi' i hi h; omega

end AhlbergHoffman.Strict.Improvement.OneCapAux
