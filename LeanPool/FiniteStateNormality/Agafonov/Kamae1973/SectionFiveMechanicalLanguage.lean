/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.SectionFiveAffineMechanical
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith

/-!
# Finite languages of mechanical words

For a phase in the unit interval, the successive ceiling values form a
coordinatewise increasing chain. Their sum changes by at most one at each
coordinate, so there are at most n+1 possible prefix vectors and hence at
most n+1 mechanical words. This is the finite complexity estimate in
Kamae (1973), Example 2; see the cut-point proof in the cold review,
pp. 198–219.
-/

@[expose] public section



namespace Agafonov.Kamae1973

/-- The length-n language of mechanical words with slope a and phase in
(0,1]. Kamae (1973), Example 2; the finite upper bound is reviewed on
pp. 198–219. -/
def mechanicalLanguage
    (a : ℝ) (n : ℕ) : Set (Fin n → Bool) :=
  {w | ∃ t : ℝ, t ∈ Set.Ioc (0 : ℝ) 1 ∧
    w = mechanicalWord a t n}

/-- The k-th cumulative ceiling associated with a phase. -/
private noncomputable def mechanicalPrefix (a t : ℝ) (k : ℕ) : ℤ :=
  Int.ceil (t + (k : ℝ) * a)

/-- The sum of the positive-index cumulative ceilings. -/
private noncomputable def mechanicalPrefixSum (a t : ℝ) (n : ℕ) : ℤ :=
  ∑ j : Fin n, mechanicalPrefix a t (j.val + 1)

/-- The sum of the phase-zero cumulative ceilings. -/
private noncomputable def mechanicalPrefixBase (a : ℝ) (n : ℕ) : ℤ :=
  ∑ j : Fin n, Int.ceil (((j.val + 1 : ℕ) : ℝ) * a)

/-- The increase of the cumulative-ceiling sum from phase zero. -/
private noncomputable def mechanicalPhaseCode (a : ℝ) (n : ℕ) (t : ℝ) : ℤ :=
  mechanicalPrefixSum a t n - mechanicalPrefixBase a n

/-- The ceiling of a phase in (0,1] is one. -/
private theorem mechanicalCeil_eq_one {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Int.ceil t = 1 := by
  rw [Int.ceil_eq_iff]
  constructor
  · simpa using ht.1
  · exact_mod_cast ht.2

/-- Every cumulative ceiling rises by an amount between zero and one as
the phase moves from zero to a point in (0,1]. -/
private theorem mechanicalPrefixSum_bounds
    (a t : ℝ) (n : ℕ)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    mechanicalPrefixBase a n ≤ mechanicalPrefixSum a t n ∧
      mechanicalPrefixSum a t n ≤ mechanicalPrefixBase a n + (n : ℤ) := by
  have hlo (j : Fin n) :
      Int.ceil (((j.val + 1 : ℕ) : ℝ) * a) ≤
        mechanicalPrefix a t (j.val + 1) := by
    let z : ℝ := ((j.val + 1 : ℕ) : ℝ) * a
    change Int.ceil z ≤ Int.ceil (t + z)
    apply Int.ceil_mono
    have ht0 : 0 ≤ t := ht.1.le
    linarith
  have hhigh (j : Fin n) :
      mechanicalPrefix a t (j.val + 1) ≤
        Int.ceil (((j.val + 1 : ℕ) : ℝ) * a) + 1 := by
    let z : ℝ := ((j.val + 1 : ℕ) : ℝ) * a
    change Int.ceil (t + z) ≤ Int.ceil z + 1
    calc
      Int.ceil (t + z) ≤ Int.ceil (z + 1) :=
        Int.ceil_mono (by linarith [ht.2])
      _ = Int.ceil z + 1 := by
        simp
  constructor
  · unfold mechanicalPrefixSum mechanicalPrefixBase
    exact Finset.sum_le_sum fun j hj => hlo j
  · calc
      mechanicalPrefixSum a t n ≤
          ∑ j : Fin n,
            (Int.ceil (((j.val + 1 : ℕ) : ℝ) * a) + 1) :=
        Finset.sum_le_sum fun j hj => hhigh j
      _ = mechanicalPrefixBase a n + (n : ℤ) := by
        simp [mechanicalPrefixBase, Finset.sum_add_distrib]

/-- Equal sums of two ordered phase-prefix vectors force equality in every
coordinate. -/
private theorem mechanicalPrefix_eq_of_sum_eq_of_le
    {a t s : ℝ} {n : ℕ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (hts : t ≤ s)
    (hsum : mechanicalPrefixSum a t n = mechanicalPrefixSum a s n) :
    ∀ k ≤ n, mechanicalPrefix a t k = mechanicalPrefix a s k := by
  have hprefix (j : Fin n) :
      mechanicalPrefix a t (j.val + 1) ≤
        mechanicalPrefix a s (j.val + 1) := by
    unfold mechanicalPrefix
    exact Int.ceil_mono (by linarith)
  have hsumdiff :
      (∑ j : Fin n,
        (mechanicalPrefix a s (j.val + 1) -
          mechanicalPrefix a t (j.val + 1))) = 0 := by
    rw [Finset.sum_sub_distrib]
    change mechanicalPrefixSum a s n - mechanicalPrefixSum a t n = 0
    linarith
  have hcoord (j : Fin n) :
      mechanicalPrefix a t (j.val + 1) =
        mechanicalPrefix a s (j.val + 1) := by
    have hsingle :
        mechanicalPrefix a s (j.val + 1) -
            mechanicalPrefix a t (j.val + 1) ≤
          ∑ i : Fin n,
            (mechanicalPrefix a s (i.val + 1) -
              mechanicalPrefix a t (i.val + 1)) :=
      Finset.single_le_sum
        (f := fun i : Fin n =>
          mechanicalPrefix a s (i.val + 1) -
            mechanicalPrefix a t (i.val + 1))
        (fun i hi => sub_nonneg.mpr (hprefix i))
        (Finset.mem_univ j)
    rw [hsumdiff] at hsingle
    have hle := hprefix j
    omega
  intro k hk
  cases k with
  | zero =>
      simp [mechanicalPrefix, mechanicalCeil_eq_one ht,
        mechanicalCeil_eq_one hs]
  | succ k =>
      simpa using hcoord ⟨k, by omega⟩

/-- The mechanical word is determined by its cumulative ceilings. -/
private theorem mechanicalWord_eq_of_prefix_eq
    {a t s : ℝ} {n : ℕ}
    (hp : ∀ k ≤ n, mechanicalPrefix a t k = mechanicalPrefix a s k) :
    mechanicalWord a t n = mechanicalWord a s n := by
  funext j
  have h0 := hp j.val (by omega)
  have h1 := hp (j.val + 1) (by omega)
  have h0' :
      Int.ceil (t + (j.val : ℝ) * a) =
        Int.ceil (s + (j.val : ℝ) * a) := by
    simpa [mechanicalPrefix] using h0
  have h1' :
      Int.ceil (t + ((j.val + 1 : ℕ) : ℝ) * a) =
        Int.ceil (s + ((j.val + 1 : ℕ) : ℝ) * a) := by
    simpa [mechanicalPrefix] using h1
  simp only [mechanicalWord]
  rw [h1', h0']

/-- The phase code lies in the integer interval from zero to n. -/
private theorem mechanicalPhaseCode_mem
    (a : ℝ) (n : ℕ) (t : ℝ)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    mechanicalPhaseCode a n t ∈ Set.Icc (0 : ℤ) (n : ℤ) := by
  have hbounds := mechanicalPrefixSum_bounds a t n ht
  simp only [Set.mem_Icc]
  dsimp [mechanicalPhaseCode]
  constructor <;> omega

open Classical in
/-- Assign each word in the language the phase code of one witnessing
phase. -/
private noncomputable def mechanicalLanguageCode
    (a : ℝ) (n : ℕ) (w : Fin n → Bool) : ℤ :=
  if hw : w ∈ mechanicalLanguage a n then
    mechanicalPhaseCode a n (Classical.choose hw)
  else 0

/-- A word's chosen phase code belongs to the interval of n+1 integers. -/
private theorem mechanicalLanguageCode_mem
    (a : ℝ) (n : ℕ) {w : Fin n → Bool}
    (hw : w ∈ mechanicalLanguage a n) :
    mechanicalLanguageCode a n w ∈ Set.Icc (0 : ℤ) (n : ℤ) := by
  have hspec := Classical.choose_spec hw
  have hbound :=
    mechanicalPhaseCode_mem a n (Classical.choose hw) hspec.1
  simpa [mechanicalLanguageCode, hw] using hbound

/-- Two words with the same phase code are equal. The phases are comparable;
monotonicity of every cumulative ceiling and equality of their sums force
all cumulative ceilings, and hence all letters, to agree. -/
private theorem mechanicalLanguageCode_injOn
    (a : ℝ) (n : ℕ) :
    Set.InjOn (mechanicalLanguageCode a n) (mechanicalLanguage a n) := by
  intro w hw v hv hcode
  let t := Classical.choose hw
  let s := Classical.choose hv
  have ht : t ∈ Set.Ioc (0 : ℝ) 1 := by
    dsimp [t]
    exact (Classical.choose_spec hw).1
  have hs : s ∈ Set.Ioc (0 : ℝ) 1 := by
    dsimp [s]
    exact (Classical.choose_spec hv).1
  have hwt : w = mechanicalWord a t n := by
    simpa [t] using (Classical.choose_spec hw).2
  have hvw : v = mechanicalWord a s n := by
    simpa [s] using (Classical.choose_spec hv).2
  have hphasecode :
      mechanicalPhaseCode a n t = mechanicalPhaseCode a n s := by
    have h := hcode
    unfold mechanicalLanguageCode at h
    rw [dite_eq_left hw, dite_eq_left hv] at h
    exact h
  have hsum :
      mechanicalPrefixSum a t n = mechanicalPrefixSum a s n := by
    dsimp [mechanicalPhaseCode] at hphasecode
    linarith
  rcases le_total t s with hts | hst
  · have hp :=
      mechanicalPrefix_eq_of_sum_eq_of_le ht hs hts hsum
    have hwords := mechanicalWord_eq_of_prefix_eq hp
    exact hwt.trans (hwords.trans hvw.symm)
  · have hp :=
      mechanicalPrefix_eq_of_sum_eq_of_le hs ht hst hsum.symm
    have hwords := (mechanicalWord_eq_of_prefix_eq hp).symm
    exact hwt.trans (hwords.trans hvw.symm)

/-- The mechanical language is finite because its ambient word space is
finite. Kamae (1973), Example 2, p. 149. -/
theorem mechanicalLanguage_finite
    (a : ℝ) (n : ℕ) :
    (mechanicalLanguage a n).Finite := by
  exact Set.finite_univ.subset (Set.subset_univ _)

/-- The number of length-n mechanical words with slope in (0,1] is at
most n+1. The proof codes each word by the increase in the sum of its
cumulative ceilings. Kamae (1973), Example 2; see the cut-point argument
in the cold review, pp. 198–219. -/
theorem mechanicalLanguage_ncard_le
    (a : ℝ) (_ha0 : 0 < a) (_ha1 : a ≤ 1) (n : ℕ) :
    (mechanicalLanguage a n).ncard ≤ n + 1 := by
  classical
  let T : Set ℤ :=
    (Finset.Icc (0 : ℤ) (n : ℤ) : Finset ℤ)
  have hTfinite : T.Finite := by
    dsimp [T]
    exact Finset.finite_toSet _
  have hTcard : T.ncard = n + 1 := by
    change ((Finset.Icc (0 : ℤ) (n : ℤ) : Finset ℤ) : Set ℤ).ncard = n + 1
    rw [Set.ncard_coe_finset, Int.card_Icc]
    omega
  have hmap : ∀ w ∈ mechanicalLanguage a n,
      mechanicalLanguageCode a n w ∈ T := by
    intro w hw
    simpa [T] using mechanicalLanguageCode_mem a n hw
  have hinj : Set.InjOn (mechanicalLanguageCode a n)
      (mechanicalLanguage a n) :=
    mechanicalLanguageCode_injOn a n
  calc
    (mechanicalLanguage a n).ncard ≤ T.ncard :=
      Set.ncard_le_ncard_of_injOn
        (s := mechanicalLanguage a n) (t := T)
        (mechanicalLanguageCode a n) hmap hinj hTfinite
    _ = n + 1 := hTcard


end Agafonov.Kamae1973
