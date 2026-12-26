/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicSignedLeftOnly
public import LeanPool.BurnsideX.Proof.Semicanonical.PeriodicSignedRightOnly
public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationMatchedTablePeriodicity

/-! # Actual periodic transport of all eight local measure corners -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

section

variable
    {m n r J : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    {A : FreeGroup (Fin m)} {E : Fin J → Fin J → Prop} [DecidableRel E]
    {lengths : Fin J → ℕ} {cores : Fin J → List (Fin m × Bool)}
    {coreRoots : Fin J → FreeGroup (Fin m)}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc sideOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots sideRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {familyLeft familyRight signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    (hFamily : RankCertificationFamilyHypotheses m n r J A E lengths cores coreRoots
      words familyOcc familyRoots familyLeft familyRight sideOcc sideRoots)
    (hNarrow : ∀ p : Fin J, (familyOcc ∅ p).2.1.length ≤ (n - 123) * lengths p)
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    (i j k : Bool → Fin J) (hcoverLeft : ∀ t, i t ⋖ j t) (hcoverRight : ∀ t, j t ⋖ k t)
    (a b c : FreeGroup (Fin m)) (u z reserve bridgeLeft bridgeRight : List (Fin m × Bool))
    (hRootI : ∀ t, familyRoots ∅ (i t) = a)
    (hRootJ : ∀ t, familyRoots ∅ (j t) = b)
    (hRootK : ∀ t, familyRoots ∅ (k t) = c)
    (hBodyI : ∀ t, (familyOcc ∅ (i t)).2.1 = u)
    (hBodyJ : ∀ t, (familyOcc ∅ (j t)).2.1 = z)
    (hzGuard : z = (List.replicate 31 b.toWord).flatten ++
      (List.replicate 16 b.toWord).flatten ++ reserve)
    (hReserve : 31 * b.toWord.length ≤ reserve.length)
    (hBridgeLeft : ∀ t, (familyOcc ∅ (i t)).2.2 = bridgeLeft ++
      z.drop (31 * b.toWord.length) ++ (familyOcc ∅ (j t)).2.2)
    (hBridgeRight : ∀ t, (familyOcc ∅ (k t)).1 = (familyOcc ∅ (j t)).1 ++
      (List.replicate 31 b.toWord).flatten ++ (List.replicate 16 b.toWord).flatten ++ bridgeRight)
    (hRightNonempty : ∀ t, (familyOcc ∅ (j t)).2.2 ≠ [])
    (hRightLetter : ((familyOcc ∅ (j false)).2.2).head? = ((familyOcc ∅ (j true)).2.2).head?)
    (hLeftLetter : ((familyOcc ∅ (j false)).1).getLast? =
      ((familyOcc ∅ (j true)).1).getLast?)

namespace rank_certification_periodic_eight_measure_corners_eq

include hm hn hbound hr hprev hFamily hNarrow hSigned hTables i j k hcoverLeft hcoverRight a b c
    u z reserve bridgeLeft bridgeRight hRootI hRootJ hRootK hBodyI hBodyJ hzGuard hReserve
    hBridgeLeft hBridgeRight hRightNonempty hRightLetter hLeftLetter in
private theorem measure_corners_of_own_complement
    (hij : ∀ (t : Bool), i t < j t) (hjk : ∀ (t : Bool), j t < k t) :
    let v : Bool → List (Fin m × Bool) := fun t => (familyOcc ∅ (k t)).2.1
    ∀ (_ : ∀ (t : Bool), (familyOcc ∅ (k t)).2.1 = v t),
    ∀ (_ : b ^ n ∈ relators n r),
    ∀ (_ : ∀ (t : Bool), a.toWord.length = lengths (i t)),
    ∀ (_ : ∀ (t : Bool), b.toWord.length = lengths (j t)),
    ∀ (_ : ∀ (t : Bool), (familyOcc ∅ (j t)).1 ≠ []),
    ∀ (_ : ∀ (t : Bool), c.toWord.length = lengths (k t)),
    ∀ (_ : (signedOcc {j false} (j false)).2.1 = (signedOcc {j true} (j true)).2.1),
    ∀ (l own q : Bool), cost (j false) l own q = cost (j true) l own q := by
  classical
  intro v hBodyK hb haLen hbLen hLeftNonempty hcLen hOwnZero
  have hLeftOwn :=
    rank_certification_left_neighbour_own_complement_eq_of_variable_right_endpoint
      hm hn hbound hr hprev hFamily hNarrow hSigned i j k hij hjk a b c u z reserve bridgeLeft
          bridgeRight
      v hRootI hRootJ hRootK hBodyI hBodyJ hBodyK hzGuard hBridgeLeft hBridgeRight
      hRightNonempty hRightLetter
  have hRightOwn :=
    rank_certification_right_neighbour_own_complement_eq
      hm hn hbound hr hprev hFamily hNarrow hSigned i j k hij hjk a b c u z reserve bridgeLeft
          bridgeRight
      hRootI hRootJ hRootK hBodyI hBodyJ hzGuard hReserve hBridgeLeft hBridgeRight hLeftLetter
  have hUpperI : u.length ≤ (n - 123) * a.toWord.length := by
    simpa only [hBodyI false, ← haLen false] using hNarrow (i false)
  obtain ⟨hLeftFalse, _hLeftGuard⟩ :=
    rank_certification_right_neighbour_guarded_eq_at_masks hm hn hbound hr hprev hFamily hSigned
      (fun _ => ∅) i j (by simp) (by simp) hij a b u z bridgeLeft reserve
      hRootI hRootJ hBodyI hBodyJ hUpperI hzGuard hBridgeLeft hRightNonempty hRightLetter
  simp only [Finset.insert_empty] at hLeftFalse
  have hUpperK (t : Bool) : (familyOcc ∅ (k t)).2.1.length ≤ (n - 123) * c.toWord.length := by
    simpa only [← hcLen t] using hNarrow (k t)
  have hRightFalse :=
    rank_certification_left_neighbour_body_and_right_letter_eq_of_common_source_cut
      hm hn hbound hr hprev hFamily hSigned (fun _ => ∅) k j (by simp) (by simp) hjk c b hb
      (List.replicate 31 b.toWord).flatten bridgeRight (fun _ => reserve)
      hRootK hUpperK hbLen (by intro t; simpa only [hBodyJ t] using hzGuard)
      (by intro t; simpa only [← hbLen t] using hReserve) hBridgeRight hLeftNonempty hLeftLetter
  simp only [Finset.insert_empty] at hRightFalse
  let mask : Bool → Bool → Bool → Finset (Fin J) := fun t l q =>
    (if l then {i t} else ∅) ∪ (if q then {k t} else ∅)
  let corner := fun t l own q : Bool => if own then insert (j t) (mask t l q) else mask t l q
  have hRep (t l own q : Bool) :
      ((signedOcc (corner t l own q) (j t)).2.1.length : ℚ) / lengths (j t) =
        cost (j t) l own q := by
    apply hTables.represents
    · intro p hp
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ p⟩
      intro hpj
      subst p
      cases l <;> cases q <;> simp [mask, ne_of_gt (hij t), ne_of_lt (hjk t)] at hp
    · intro p hp
      have heq : p = i t := hp.unique_left (hcoverLeft t)
      subst p
      cases l <;> cases q <;> simp [mask, ne_of_lt ((hij t).trans (hjk t))]
    · intro p hp
      have heq : p = k t := hp.unique_right (hcoverRight t)
      subst p
      cases l <;> cases q <;> simp [mask, ne_of_gt ((hij t).trans (hjk t))]
  have hLength : lengths (j false) = lengths (j true) := (hbLen false).symm.trans (hbLen true)
  have hZeroBody (own : Bool) :
      (signedOcc (corner false false own false) (j false)).2.1 =
        (signedOcc (corner true false own false) (j true)).2.1 := by
    cases own with
    | false =>
      simp only [corner, mask, Bool.false_eq_true, ite_false, Finset.union_empty]
      rw [((hSigned.side ∅ (j false)).unprocessed (by simp)).1,
        ((hSigned.side ∅ (j true)).unprocessed (by simp)).1, hBodyJ false, hBodyJ true]
    | true => simpa only [corner, mask, Bool.false_eq_true, ite_false, ite_true,
        Finset.union_empty, Finset.insert_empty] using hOwnZero
  have hLeftBody (own : Bool) :
      (signedOcc (corner false true own false) (j false)).2.1 =
        (signedOcc (corner true true own false) (j true)).2.1 := by
    cases own with
    | false => simpa only [corner, mask, Bool.false_eq_true, ite_false, ite_true,
        Finset.union_empty] using hLeftFalse.1
    | true => simpa only [corner, mask, Bool.false_eq_true, ite_false, ite_true,
        Finset.union_empty] using hLeftOwn.1
  have hRightBody (own : Bool) :
      (signedOcc (corner false false own true) (j false)).2.1 =
        (signedOcc (corner true false own true) (j true)).2.1 := by
    cases own with
    | false => simpa only [corner, mask, Bool.false_eq_true, ite_false, ite_true,
        Finset.empty_union] using hRightFalse.1
    | true => simpa only [corner, mask, Bool.false_eq_true, ite_false, ite_true,
        Finset.empty_union] using hRightOwn.1
  have hZero (own : Bool) : cost (j false) false own false = cost (j true) false own false := by
    rw [← hRep false false own false, ← hRep true false own false, hZeroBody own, hLength]
  have hLeft (own : Bool) : cost (j false) true own false = cost (j true) true own false := by
    rw [← hRep false true own false, ← hRep true true own false, hLeftBody own, hLength]
  have hRight (own : Bool) : cost (j false) false own true = cost (j true) false own true := by
    rw [← hRep false false own true, ← hRep true false own true, hRightBody own, hLength]
  intro l own q
  cases l with
  | false =>
    cases q with
    | false => exact hZero own
    | true => exact hRight own
  | true =>
    cases q with
    | false => exact hLeft own
    | true =>
      have hrect := hTables.rectangle (j false) own
      have hrect' := hTables.rectangle (j true) own
      linarith only [hrect, hrect', hZero own, hLeft own, hRight own]

end rank_certification_periodic_eight_measure_corners_eq

open rank_certification_periodic_eight_measure_corners_eq

include hm hn hbound hr hprev hFamily hNarrow hSigned hTables i j k hcoverLeft hcoverRight a b c
    u z reserve bridgeLeft bridgeRight hRootI hRootJ hRootK hBodyI hBodyJ hzGuard hReserve
    hBridgeLeft hBridgeRight hRightNonempty hRightLetter hLeftLetter in
/-- Actual guarded source cuts construct the six base signed-body corners.
The proved rectangle law then gives all eight measure corners. Right endpoint
bodies may vary along their common aligned root; no minimizing frame is assumed. -/
theorem rank_certification_periodic_eight_measure_corners_eq :
    ∀ l own q, cost (j false) l own q = cost (j true) l own q := by
  have hactive (p : Fin J) : p ∈ Finset.univ \ (∅ : Finset (Fin J)) := by simp
  have hij (t : Bool) : i t < j t := (hcoverLeft t).lt
  have hjk (t : Bool) : j t < k t := (hcoverRight t).lt
  have hji (t : Bool) : j t ≠ i t := ne_of_gt (hij t)
  have hki (t : Bool) : k t ≠ i t := ne_of_gt ((hij t).trans (hjk t))
  let v := fun t => (familyOcc ∅ (k t)).2.1
  have hBodyK (t : Bool) : (familyOcc ∅ (k t)).2.1 = v t := rfl
  have ha : a ^ n ∈ relators n r := by
    simpa only [hRootI false] using (hFamily.stage ∅).relator (i false) (hactive _)
  have hb : b ^ n ∈ relators n r := by
    simpa only [hRootJ false] using (hFamily.stage ∅).relator (j false) (hactive _)
  have haLen (t : Bool) : a.toWord.length = lengths (i t) := by
    simpa only [hRootI t] using (hFamily.stage ∅).period_length (i t) (hactive _)
  have hbLen (t : Bool) : b.toWord.length = lengths (j t) := by
    simpa only [hRootJ t] using (hFamily.stage ∅).period_length (j t) (hactive _)
  obtain ⟨KI, hFracI⟩ := (hFamily.stage ∅).fractional (i false) (hactive _)
  have hu : u <+: (List.replicate KI a.toWord).flatten := by
    simpa only [hRootI false, hBodyI false] using hFracI
  have huLong : 78 * a.toWord.length ≤ u.length := by
    simpa only [hBodyI false, ← haLen false] using (hFamily.original_bounds (i false)).1
  obtain ⟨leftFacing, huGuard, hLeftReserve⟩ := exists_original_periodic_guard_at_offset
    a.toWord u KI 15 16 47 hu (by simpa only [show 15 + 16 + 47 = 78 from rfl] using huLong)
  have hzDrop : z.drop (31 * b.toWord.length) = (List.replicate 16 b.toWord).flatten ++
      reserve := by
    rw [hzGuard]
    simpa only [List.append_assoc, PowerRemainder.length_flatten_replicate] using
      (List.drop_left (l₁ := (List.replicate 31 b.toWord).flatten)
        (l₂ := (List.replicate 16 b.toWord).flatten ++ reserve))
  have hOriginalCut (t : Bool) : (familyOcc ∅ (j t)).1 ++ (List.replicate 31 b.toWord).flatten =
      (familyOcc ∅ (i t)).1 ++ u ++ bridgeLeft := by
    have hIword := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
      ((hFamily.stage ∅).maximal (i t) (hactive _))).2.1
    have hJword := ((isMaximalRankOccurrence_iff n r (words ∅) _ _ _).mp
      ((hFamily.stage ∅).maximal (j t) (hactive _))).2.1
    rw [hBodyI t, hBridgeLeft t, hzDrop] at hIword
    rw [hBodyJ t, hzGuard] at hJword
    apply List.append_cancel_right (bs := (List.replicate 16 b.toWord).flatten ++ reserve ++
      (familyOcc ∅ (j t)).2.2)
    simpa only [List.append_assoc] using hJword.symm.trans hIword
  have hBeforeLength : ((familyOcc ∅ (i false)).1 ++ (List.replicate 15 a.toWord).flatten ++
      (List.replicate 15 a.toWord).flatten).length ≤ (familyOcc ∅ (j false)).1.length := by
    obtain ⟨KJ, hFracJ⟩ := (hFamily.stage ∅).fractional (j false) (hactive _)
    have he := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from (hFamily.stage ∅).maximal (i false)
        (hactive _)).end_le_start_add_sixteen
      m n hm hn hbound r hr hprev (words ∅)
      (familyOcc ∅ (i false)).1 (familyOcc ∅ (i false)).2.1 (familyOcc ∅ (i false)).2.2
      (familyOcc ∅ (j false)).1 (familyOcc ∅ (j false)).2.1 (familyOcc ∅ (j false)).2.2
      ((hFamily.stage ∅).maximal (j false) (hactive _))
      (familyRoots ∅ (i false)) (familyRoots ∅ (j false))
      ((hFamily.stage ∅).relator (i false) (hactive _)) ((hFamily.stage ∅).relator (j false)
          (hactive _))
      KI KJ hFracI hFracJ (hFamily.ordered (hij false))).1
    rw [hBodyI false, hRootI false] at he
    simp only [List.length_append, PowerRemainder.length_flatten_replicate]
    omega
  have hSplit (d : FreeGroup (Fin m)) :
      (List.replicate 16 d.toWord).flatten = (List.replicate 15 d.toWord).flatten ++ d.toWord := by
    rw [show 16 = 15 + 1 from rfl, List.replicate_add, List.flatten_append,
      List.replicate_one, List.flatten_singleton]
  have hPreOuter : (familyOcc ∅ (i false)).1 ++ (List.replicate 15 a.toWord).flatten ++
      (List.replicate 15 a.toWord).flatten <+:
        (familyOcc ∅ (j false)).1 ++ (List.replicate 31 b.toWord).flatten :=
    ⟨a.toWord ++ leftFacing ++ bridgeLeft, by
      simpa only [huGuard, hSplit, List.append_assoc] using (hOriginalCut false).symm⟩
  obtain ⟨before, hbefore⟩ := List.prefix_of_prefix_length_le hPreOuter
    (List.prefix_append (familyOcc ∅ (j false)).1 (List.replicate 31 b.toWord).flatten)
        hBeforeLength
  have hCommonBefore : u ++ bridgeLeft = (List.replicate 15 a.toWord).flatten ++
      (List.replicate 15 a.toWord).flatten ++ before ++ (List.replicate 31 b.toWord).flatten := by
    apply List.append_cancel_left (as := (familyOcc ∅ (i false)).1)
    simpa only [← hbefore, List.append_assoc] using (hOriginalCut false).symm
  have hBefore (t : Bool) : (familyOcc ∅ (j t)).1 = (familyOcc ∅ (i t)).1 ++
      (List.replicate 15 a.toWord).flatten ++ (List.replicate 15 a.toWord).flatten ++ before := by
    apply List.append_cancel_right (bs := (List.replicate 31 b.toWord).flatten)
    simpa only [hCommonBefore, List.append_assoc] using hOriginalCut t
  have hLeftNonempty (t : Bool) : (familyOcc ∅ (j t)).1 ≠ [] := by
    have ho := hFamily.ordered (hij t)
    change (familyOcc ∅ (i t)).1.length < (familyOcc ∅ (j t)).1.length at ho
    intro he
    rw [he] at ho
    simp only [List.length_nil] at ho
    omega
  have hc : c ^ n ∈ relators n r := by
    simpa only [hRootK false] using (hFamily.stage ∅).relator (k false) (hactive _)
  have hcLen (t : Bool) : c.toWord.length = lengths (k t) := by
    simpa only [hRootK t] using (hFamily.stage ∅).period_length (k t) (hactive _)
  have hFracC (t : Bool) : ∃ KC : ℕ, v t <+: (List.replicate KC c.toWord).flatten := by
    simpa only [hRootK t, hBodyK t] using (hFamily.stage ∅).fractional (k t) (hactive _)
  choose KC hFracC using hFracC
  have hvLong (t : Bool) : 78 * c.toWord.length ≤ (v t).length := by
    simpa only [hBodyK t, ← hcLen t] using (hFamily.original_bounds (k t)).1
  have hGuardC (t : Bool) := exists_original_periodic_guard_at_offset
    c.toWord (v t) (KC t) 47 16 15 (hFracC t)
      (by simpa only [show 47 + 16 + 15 = 78 from rfl] using hvLong t)
  choose rightPad hvGuard _hPadReserve using hGuardC
  have hOriginalTail (t : Bool) : reserve ++ (familyOcc ∅ (j t)).2.2 =
      bridgeRight ++ v t ++ (familyOcc ∅ (k t)).2.2 := by
    have hJword := ((isMaximalRankOccurrence_iff n r A _ _ _).mp (by
      simpa only [hFamily.source] using (hFamily.stage ∅).maximal (j t) (hactive _))).2.1
    have hKword := ((isMaximalRankOccurrence_iff n r A _ _ _).mp (by
      simpa only [hFamily.source] using (hFamily.stage ∅).maximal (k t) (hactive _))).2.1
    apply List.append_cancel_left (as := (familyOcc ∅ (j t)).1 ++
      (List.replicate 31 b.toWord).flatten ++ (List.replicate 16 b.toWord).flatten)
    simpa only [hBodyJ t, hBodyK t, hzGuard, hBridgeRight t, List.append_assoc]
      using hJword.symm.trans hKword
  have hAfterLength : reserve.length ≤ (bridgeRight ++ (List.replicate 47
      c.toWord).flatten).length := by
    obtain ⟨KJ, hFracJ⟩ := (hFamily.stage ∅).fractional (j false) (hactive _)
    have he := ((show IsMaximalRankOccurrence _ _ _ _ _ _ from (hFamily.stage ∅).maximal (j false)
        (hactive _)).end_le_start_add_sixteen
      m n hm hn hbound r hr hprev (words ∅)
      (familyOcc ∅ (j false)).1 (familyOcc ∅ (j false)).2.1 (familyOcc ∅ (j false)).2.2
      (familyOcc ∅ (k false)).1 (familyOcc ∅ (k false)).2.1 (familyOcc ∅ (k false)).2.2
      ((hFamily.stage ∅).maximal (k false) (hactive _))
      (familyRoots ∅ (j false)) (familyRoots ∅ (k false))
      ((hFamily.stage ∅).relator (j false) (hactive _)) ((hFamily.stage ∅).relator (k false)
          (hactive _))
      KJ (KC false) hFracJ (by simpa only [← hBodyK false, ← hRootK false] using hFracC false)
          (hFamily.ordered (hjk false))).2
    rw [hBodyJ false, hzGuard, hBridgeRight false, hRootK false] at he
    simp only [List.length_append, PowerRemainder.length_flatten_replicate] at he ⊢
    omega
  have hAfterPrefix : reserve <+: bridgeRight ++ (List.replicate 47 c.toWord).flatten :=
    List.prefix_of_prefix_length_le
      (List.prefix_append reserve (familyOcc ∅ (j false)).2.2)
      (show bridgeRight ++ (List.replicate 47 c.toWord).flatten <+:
          reserve ++ (familyOcc ∅ (j false)).2.2 from
        ⟨(List.replicate 16 c.toWord).flatten ++ rightPad false ++ (familyOcc ∅ (k false)).2.2,
          by simpa only [hvGuard false, List.append_assoc] using (hOriginalTail false).symm⟩)
      hAfterLength
  obtain ⟨after, hAfterCut⟩ := hAfterPrefix
  have hAfter (t : Bool) : (familyOcc ∅ (j t)).2.2 = after ++
      (List.replicate 16 c.toWord).flatten ++ rightPad t ++ (familyOcc ∅ (k t)).2.2 := by
    apply List.append_cancel_left (as := reserve)
    have hw := hOriginalTail t
    simp only [hvGuard t, ← List.append_assoc] at hw
    rw [← hAfterCut] at hw
    simpa only [List.append_assoc] using hw
  have hOwnZero :
      (signedOcc {j false} (j false)).2.1 = (signedOcc {j true} (j true)).2.1 := by
    have hJEmpty (t : Bool) := ((hSigned.side ∅ (j t)).unprocessed (by simp)).1
    have hIEmpty (t : Bool) := ((hSigned.side ∅ (i t)).unprocessed (by simp)).1
    have hKEmpty (t : Bool) := ((hSigned.side ∅ (k t)).unprocessed (by simp)).1
    have hout := rank_certification_own_complement_eq_of_common_guarded_source_cuts
      hm hn hbound hr hprev hFamily hSigned (fun _ => ∅) i j k (by simp) hij hjk
      b a c ha hc z before after
      (fun _ => (List.replicate 15 a.toWord).flatten) (fun _ => leftFacing)
      (fun _ => (List.replicate 47 c.toWord).flatten) rightPad hRootJ hBodyJ haLen hcLen
      (by intro t; simpa only [hIEmpty t, hBodyI t] using huGuard)
      (by intro t; simpa only [hKEmpty t, hBodyK t] using hvGuard t)
      (by intro t; omega)
      (by intro t; simp only [PowerRemainder.length_flatten_replicate]; exact le_rfl)
      (by intro t; simpa only [hIEmpty t, List.append_assoc] using hBefore t)
      (by intro t; simpa only [hKEmpty t, List.append_assoc] using hAfter t)
    simpa only [Finset.insert_empty] using hout.1
  exact measure_corners_of_own_complement
    hm hn hbound hr hprev hFamily hNarrow hSigned hTables i j k hcoverLeft hcoverRight a b c
    u z reserve bridgeLeft bridgeRight hRootI hRootJ hRootK hBodyI hBodyJ hzGuard hReserve
    hBridgeLeft hBridgeRight hRightNonempty hRightLetter hLeftLetter hij hjk hBodyK hb haLen hbLen
    hLeftNonempty hcLen hOwnZero

end

/-- A label period at least two in the actual original baselines and
actual local rows is incompatible with continuation of the supplied scan.
The two neighbouring bits are forced by their own high rows. -/
theorem rank_certification_scan_false_of_periodic_rows_of_initial_own_eq
    {m n r J : ℕ} {E : Fin J → Fin J → Prop} {lengths : Fin J → ℕ}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    (hn : 30 ≤ n)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (base period : ℕ) (hperiod : 2 ≤ period) (hbase : start ≤ base)
    (hinside : base + 3 * period < start + t)
    (hInitialOwn : g base = g (base + period))
    (hRows : ∀ q, base + 1 ≤ q → ∀ hqhi : q ≤ base + period + 1, ∀ l o z,
      cost ⟨q, by have := hScan.end_bound; omega⟩ l o z =
        cost ⟨q + period, by have := hScan.end_bound; omega⟩ l o z) : False := by
  have hend := hScan.end_bound
  let first := base + 1 - start
  have hf : start + first = base + 1 := by dsimp [first]; omega
  apply no_periodic_scan_of_matching_tables hSigned hTables hn le_rfl hScan first period
    (by omega) (by omega) (by omega)
  · simpa only [← Nat.add_assoc, hf, Nat.add_sub_cancel, show base + 1 + period - 1 = base +
      period by omega]
      using hInitialOwn
  · intro q hq hq' l o z
    have h := hRows (start + q) (by omega) (by omega) l o z
    simpa only [Nat.add_assoc] using h

theorem rank_certification_scan_false_of_period_one_rows_of_initial_own_eq
    {m n r J : ℕ} {E : Fin J → Fin J → Prop} {lengths : Fin J → ℕ}
    {words : Finset (Fin J) → FreeGroup (Fin m)}
    {familyOcc signedOcc : Finset (Fin J) → Fin J →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {familyRoots signedRoots : Finset (Fin J) → Fin J → FreeGroup (Fin m)}
    {signedLeft signedRight : Finset (Fin J) → Fin J → List (Fin m × Bool)}
    {sideCores : Fin J → Bool → List (Fin m × Bool)}
    {sideCoreRoots : Fin J → Bool → FreeGroup (Fin m)}
    {cost : Fin J → Bool → Bool → Bool → ℚ}
    (hSigned : RankCertificationSignedFamilyHypotheses m n r J E lengths words familyOcc familyRoots
      signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots)
    (hTables : RankCertificationMeasureTablesHypotheses m n J lengths signedOcc cost)
    (hn : 30 ≤ n)
    {start t : ℕ} {hstart : start + 1 < J} {own : Bool}
    {g : ℕ → Bool} {mask : Finset (Fin J)} {T : FreeGroup (Fin m)}
    (hScan : RankCertificationScanWordHypotheses m n r J lengths words signedOcc signedRoots
      start t hstart own
      (fun q => ((n / 2 : ℕ) : ℚ) + 46 + if rankCertificationSequence q then 31 else 0) g mask T)
    (base : ℕ) (hbase : start ≤ base) (hinside : base + 3 < start + t)
    (hInitialOwn : g base = g (base + 1))
    (hRows : ∀ q (hqlo : base + 1 ≤ q) (hqhi : q ≤ base + 2), ∀ l o z,
      cost ⟨q, by have := hScan.end_bound; omega⟩ l o z =
        cost ⟨q + 1, by have := hScan.end_bound; omega⟩ l o z) : False := by
  have hend := hScan.end_bound
  let first := base + 1 - start
  have hf : start + first = base + 1 := by dsimp [first]; omega
  apply no_periodic_scan_of_matching_tables hSigned hTables hn le_rfl hScan first 1
    (by omega) (by omega) (by omega)
  · simpa only [← Nat.add_assoc, hf, Nat.add_sub_cancel, show base + 1 + 1 - 1 = base + 1 by omega]
      using hInitialOwn
  · intro q hq hq' l o z
    have h := hRows (start + q) (by omega) (by omega) l o z
    simpa only [Nat.add_assoc] using h

end BurnsideX.Proof
