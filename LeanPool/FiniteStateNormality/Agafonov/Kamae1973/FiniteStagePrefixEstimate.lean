/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.PaintedPrefixCounts

/-!
# Uniform prefix estimates inside a painted stage

Complete macroblocks contribute typical selected blocks.  Their internal word
counts are reindexed as physical starts of the painted stage, while the
uncovered macroblock fraction, the incomplete final macroblock, and block-edge
starts are bounded separately.  This is the uniform-prefix estimate in Kamae
(1973), Theorem 3, p. 139.
-/

@[expose] public section



namespace Agafonov.Kamae1973
open scoped BigOperators
noncomputable section

private theorem typical_internalOccurrence_abs
    {b L R r : ℕ} (P : LetterDistribution b)
    {β : ℝ} (hL : 0 < L)
    {u : Fin L → Fin b} (hu : IsTypicalWord P L R β u)
    (hr : 1 ≤ r) (hrR : r ≤ R) (w : Fin r → Fin b) :
    |(internalOccurrenceCount u w : ℝ) -
        (L : ℝ) * P.wordMass (List.ofFn w)| ≤
      β * (L : ℝ) := by
  have htyp := hu r hr hrR w
  have hLne : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hid :
      (internalFrequency u w - P.wordMass (List.ofFn w)) * (L : ℝ) =
        (internalOccurrenceCount u w : ℝ) -
          (L : ℝ) * P.wordMass (List.ofFn w) := by
    unfold internalFrequency
    field_simp [hLne]
  have hLnonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  calc
    |(internalOccurrenceCount u w : ℝ) -
        (L : ℝ) * P.wordMass (List.ofFn w)| =
      |(internalFrequency u w - P.wordMass (List.ofFn w)) * (L : ℝ)| :=
        congrArg abs hid.symm
    _ = |internalFrequency u w - P.wordMass (List.ofFn w)| * |(L : ℝ)| :=
      abs_mul _ _
    _ = |internalFrequency u w - P.wordMass (List.ofFn w)| * (L : ℝ) := by
      rw [abs_of_nonneg hLnonneg]
    _ ≤ β * (L : ℝ) :=
      mul_le_mul_of_nonneg_right htyp hLnonneg

private theorem prefixTypicalSum_abs
    {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    {K r : ℕ} (hKH : K ≤ data.macroblocks)
    (hr : 1 ≤ r) (hrR : r ≤ R) (w : Fin r → Fin b) :
    |(∑ j : PrefixBlockIndex K param.blocksPerMacro,
        (internalOccurrenceCount
          (data.labels (prefixBlockLift hKH j)) w : ℝ)) -
        ((K * (param.blocksPerMacro - 1) *
          param.blockLength : ℕ) : ℝ) *
          P.wordMass (List.ofFn w)| ≤
      β * ((K * (param.blocksPerMacro - 1) *
        param.blockLength : ℕ) : ℝ) := by
  classical
  have hL : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hterm (j : PrefixBlockIndex K param.blocksPerMacro) :
      |(internalOccurrenceCount
          (data.labels (prefixBlockLift hKH j)) w : ℝ) -
        (param.blockLength : ℝ) * P.wordMass (List.ofFn w)| ≤
      β * (param.blockLength : ℝ) :=
    typical_internalOccurrence_abs P hL
      (data.labels_typical (prefixBlockLift hKH j)) hr hrR w
  have hconst :
      (∑ _j : PrefixBlockIndex K param.blocksPerMacro,
        (param.blockLength : ℝ) * P.wordMass (List.ofFn w)) =
      ((K * (param.blocksPerMacro - 1) *
        param.blockLength : ℕ) : ℝ) * P.wordMass (List.ofFn w) := by
    simp [PrefixBlockIndex, Nat.cast_mul]
    ring
  have hrewrite :
      (∑ j : PrefixBlockIndex K param.blocksPerMacro,
          (internalOccurrenceCount
            (data.labels (prefixBlockLift hKH j)) w : ℝ)) -
        ((K * (param.blocksPerMacro - 1) *
          param.blockLength : ℕ) : ℝ) * P.wordMass (List.ofFn w) =
      ∑ j : PrefixBlockIndex K param.blocksPerMacro,
        ((internalOccurrenceCount
            (data.labels (prefixBlockLift hKH j)) w : ℝ) -
          (param.blockLength : ℝ) * P.wordMass (List.ofFn w)) := by
    calc
      (∑ j : PrefixBlockIndex K param.blocksPerMacro,
          (internalOccurrenceCount
            (data.labels (prefixBlockLift hKH j)) w : ℝ)) -
        ((K * (param.blocksPerMacro - 1) *
          param.blockLength : ℕ) : ℝ) * P.wordMass (List.ofFn w) =
        (∑ j : PrefixBlockIndex K param.blocksPerMacro,
          (internalOccurrenceCount
            (data.labels (prefixBlockLift hKH j)) w : ℝ)) -
          ∑ _j : PrefixBlockIndex K param.blocksPerMacro,
            (param.blockLength : ℝ) * P.wordMass (List.ofFn w) := by
              rw [hconst]
      _ = ∑ j : PrefixBlockIndex K param.blocksPerMacro,
          ((internalOccurrenceCount
              (data.labels (prefixBlockLift hKH j)) w : ℝ) -
            (param.blockLength : ℝ) * P.wordMass (List.ofFn w)) := by
        rw [Finset.sum_sub_distrib]
  rw [hrewrite]
  calc
    |∑ j : PrefixBlockIndex K param.blocksPerMacro,
        ((internalOccurrenceCount
            (data.labels (prefixBlockLift hKH j)) w : ℝ) -
          (param.blockLength : ℝ) * P.wordMass (List.ofFn w))| ≤
      ∑ j : PrefixBlockIndex K param.blocksPerMacro,
        |(internalOccurrenceCount
            (data.labels (prefixBlockLift hKH j)) w : ℝ) -
          (param.blockLength : ℝ) * P.wordMass (List.ofFn w)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : PrefixBlockIndex K param.blocksPerMacro,
        β * (param.blockLength : ℝ) :=
      Finset.sum_le_sum (fun j _ => hterm j)
    _ = β * ((K * (param.blocksPerMacro - 1) *
        param.blockLength : ℕ) : ℝ) := by
      simp [PrefixBlockIndex, Nat.cast_mul]
      ring

private theorem prefix_geometry {b R : ℕ} {β : ℝ} {P : LetterDistribution b}
    (param : PaintingParameters P R β) (s r : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R) :
    let K := s / param.macroLength
    let blocks := K * (param.blocksPerMacro - 1)
    let covered := blocks * param.blockLength
    let edge := blocks * (r - 1)
    let good := blocks * (param.blockLength + 1 - r)
    let deficit := s - covered
    let missing := s - good
    0 ≤ β ∧ covered ≤ s ∧ K * param.macroLength ≤ s ∧ missing = deficit + edge ∧
      (deficit : ℝ) ≤ β * (s : ℝ) + (param.macroLength : ℝ) ∧
      (edge : ℝ) ≤ β * (s : ℝ) := by
  let K := s / param.macroLength
  let blocks := K * (param.blocksPerMacro - 1)
  let covered := blocks * param.blockLength
  let edge := blocks * (r - 1)
  let good := blocks * (param.blockLength + 1 - r)
  let deficit := s - covered
  let missing := s - good
  have hLpos : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hQpos : 0 < param.blocksPerMacro := by
    have htwo := param.two_le_blocksPerMacro
    omega
  have hMpos : 0 < param.macroLength := by
    rw [param.macro_eq]
    exact Nat.mul_pos hQpos hLpos
  have hrL : r ≤ param.blockLength :=
    hrR.trans param.resolution_le
  have hKM : K * param.macroLength ≤ s := by
    dsimp [K]
    exact Nat.div_mul_le_self s param.macroLength
  have hQsubLe :
      param.blocksPerMacro - 1 ≤ param.blocksPerMacro :=
    Nat.sub_le _ _
  have hslotLength :
      (param.blocksPerMacro - 1) * param.blockLength ≤
        param.blocksPerMacro * param.blockLength :=
    Nat.mul_le_mul_right param.blockLength hQsubLe
  have hcoveredKM : covered ≤ K * param.macroLength := by
    dsimp [covered, blocks]
    rw [param.macro_eq]
    have hmul := Nat.mul_le_mul_left K hslotLength
    simpa [Nat.mul_assoc] using hmul
  have hcovered : covered ≤ s := hcoveredKM.trans hKM
  have hlengthSplit :
      param.blockLength + 1 - r + (r - 1) = param.blockLength := by
    omega
  have hgoodEdge : good + edge = covered := by
    dsimp [good, edge, covered]
    calc
      blocks * (param.blockLength + 1 - r) + blocks * (r - 1) =
          blocks * ((param.blockLength + 1 - r) + (r - 1)) := by
        ring
      _ = blocks * param.blockLength := by rw [hlengthSplit]
  have hmissingEq : missing = deficit + edge := by
    dsimp [missing, deficit]
    omega
  have hQsplit :
      param.blocksPerMacro - 1 + 1 = param.blocksPerMacro := by
    omega
  have hcoverSplit :
      covered + K * param.blockLength = K * param.macroLength := by
    dsimp [covered, blocks]
    rw [param.macro_eq]
    calc
      K * (param.blocksPerMacro - 1) * param.blockLength +
          K * param.blockLength =
        K * ((param.blocksPerMacro - 1) + 1) * param.blockLength := by
          ring
      _ = K * param.blocksPerMacro * param.blockLength := by
        rw [hQsplit]
      _ = K * (param.blocksPerMacro * param.blockLength) := by
        ring
  have hdivision :
      K * param.macroLength + s % param.macroLength = s := by
    dsimp [K]
    exact Nat.div_add_mod' s param.macroLength
  have hremainder :
      s - K * param.macroLength = s % param.macroLength := by
    omega
  have hdeficitEq :
      deficit = (s - K * param.macroLength) + K * param.blockLength := by
    dsimp [deficit]
    omega
  have hmodLe : s % param.macroLength ≤ param.macroLength :=
    (Nat.mod_lt s hMpos).le
  have hdeficitNat :
      deficit ≤ K * param.blockLength + param.macroLength := by
    omega
  have hQRealPos : (0 : ℝ) < (param.blocksPerMacro : ℝ) :=
    Nat.cast_pos.mpr hQpos
  have hLRealPos : (0 : ℝ) < (param.blockLength : ℝ) :=
    Nat.cast_pos.mpr hLpos
  have hβpos : 0 < β :=
    lt_of_lt_of_le (one_div_pos.mpr hQRealPos)
      param.reciprocal_blocks_le
  have hβnonneg : 0 ≤ β := hβpos.le
  have hreciprocal :
      (1 : ℝ) ≤ β * (param.blocksPerMacro : ℝ) :=
    (div_le_iff₀ hQRealPos).1 param.reciprocal_blocks_le
  have hscaledReciprocal :=
    mul_le_mul_of_nonneg_left hreciprocal
      (mul_nonneg (Nat.cast_nonneg K)
        (Nat.cast_nonneg param.blockLength))
  have hblockLengthBound :
      ((K * param.blockLength : ℕ) : ℝ) ≤ β * (s : ℝ) := by
    calc
      ((K * param.blockLength : ℕ) : ℝ) =
          (K : ℝ) * (param.blockLength : ℝ) := by
        rw [Nat.cast_mul]
      _ ≤ ((K : ℝ) * (param.blockLength : ℝ)) *
          (β * (param.blocksPerMacro : ℝ)) := by
        simpa using hscaledReciprocal
      _ = β * ((K * param.macroLength : ℕ) : ℝ) := by
        rw [param.macro_eq]
        simp only [Nat.cast_mul]
        ring
      _ ≤ β * (s : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hKM) hβnonneg
  have hdeficitBound :
      (deficit : ℝ) ≤ β * (s : ℝ) + (param.macroLength : ℝ) := by
    calc
      (deficit : ℝ) ≤
          ((K * param.blockLength + param.macroLength : ℕ) : ℝ) :=
        Nat.cast_le.mpr hdeficitNat
      _ = ((K * param.blockLength : ℕ) : ℝ) +
          (param.macroLength : ℝ) := by
        rw [Nat.cast_add]
      _ ≤ β * (s : ℝ) + (param.macroLength : ℝ) :=
        add_le_add_left hblockLengthBound _
  have hrSub : r - 1 ≤ R - 1 :=
    Nat.sub_le_sub_right hrR 1
  have hedgeUnit :
      ((r - 1 : ℕ) : ℝ) ≤ β * (param.blockLength : ℝ) :=
    (Nat.cast_le.mpr hrSub).trans
      ((div_le_iff₀ hLRealPos).1 param.edge_le)
  have hedgeScaled :=
    mul_le_mul_of_nonneg_left hedgeUnit (Nat.cast_nonneg blocks)
  have hedgeBound : (edge : ℝ) ≤ β * (s : ℝ) := by
    calc
      (edge : ℝ) = (blocks : ℝ) * ((r - 1 : ℕ) : ℝ) := by
        simp [edge, Nat.cast_mul]
      _ ≤ (blocks : ℝ) * (β * (param.blockLength : ℝ)) :=
        hedgeScaled
      _ = β * (covered : ℝ) := by
        simp [covered, Nat.cast_mul]
        ring
      _ ≤ β * (s : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcovered) hβnonneg
  exact ⟨hβnonneg, hcovered, hKM, hmissingEq, hdeficitBound, hedgeBound⟩

/-- Every prefix of a painted stage has the prescribed Bernoulli word counts,
up to the typical-block error, uncovered macroblock mass, and internal-edge
loss.  This is the uniform within-stage estimate in Kamae (1973), Theorem 3,
p. 139. -/
theorem StageAssignmentData.prefix_count_le {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (s : ℕ) (hs : s ≤ T)
    (r : ℕ) (hr : 1 ≤ r) (hrR : r ≤ R)
    (w : Fin r → Fin b) :
    |(intervalWordCount x a s (List.ofFn w) : ℝ) -
        (s : ℝ) * P.wordMass (List.ofFn w)| ≤
      4 * β * (s : ℝ) + param.macroLength := by
  classical
  let K : ℕ := s / param.macroLength
  let blocks : ℕ := K * (param.blocksPerMacro - 1)
  let covered : ℕ := blocks * param.blockLength
  let edge : ℕ := blocks * (r - 1)
  let good : ℕ := blocks * (param.blockLength + 1 - r)
  let deficit : ℕ := s - covered
  let missing : ℕ := s - good
  let p : ℝ := P.wordMass (List.ofFn w)
  let A : ℝ :=
    ∑ j : PrefixBlockIndex K param.blocksPerMacro,
      (internalOccurrenceCount
        (data.labels (prefixBlockLift (K := K)
          (H := data.macroblocks)
          (Q := param.blocksPerMacro) (by
            dsimp [K]
            rw [data.macroblocks_eq]
            exact Nat.div_le_div_right hs) j)) w : ℝ)
  let C : ℝ := (intervalWordCount x a s (List.ofFn w) : ℝ)
  obtain ⟨hβnonneg, hcovered, hKM, hmissingEq, hdeficitBound, hedgeBound⟩ :=
    prefix_geometry param s r hr hrR
  have hLpos : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  have hKH : K ≤ data.macroblocks := by
    dsimp [K]
    rw [data.macroblocks_eq]
    exact Nat.div_le_div_right hs
  have hβcovered : β * (covered : ℝ) ≤ β * (s : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcovered) hβnonneg
  have hdeficitCast :
      (deficit : ℝ) = (s : ℝ) - (covered : ℝ) := by
    dsimp [deficit]
    rw [Nat.cast_sub hcovered]
  change missing = deficit + edge at hmissingEq
  have hmissingCast :
      (missing : ℝ) = (deficit : ℝ) + (edge : ℝ) := by
    rw [hmissingEq, Nat.cast_add]
  have hsmallSub :
      prefixInternalStartSet (Q := param.blocksPerMacro) param.macroLength param.blockLength
          data.offsets hKH hr ⊆ Finset.range s :=
    prefixInternalStartSet_subset_range
      param.macroLength param.blockLength param.blocksPerMacro
      K data.macroblocks r s param.two_le_blocksPerMacro
      param.macro_eq data.offsets hKH hr hKM
  have hsmallCard :
      (prefixInternalStartSet (Q := param.blocksPerMacro) param.macroLength param.blockLength
        data.offsets hKH hr).card = good := by
    have hcard :=
      prefixInternalStartSet_card
        param.macroLength param.blockLength param.blocksPerMacro
        K data.macroblocks r hLpos param.two_le_blocksPerMacro
        param.macro_eq data.offsets hKH hr
    simpa [good, blocks, Nat.mul_assoc] using hcard
  have hgoodCount :
      ((((prefixInternalStartSet (Q := param.blocksPerMacro) param.macroLength param.blockLength
          data.offsets hKH hr).filter (stageHit x a w)).card : ℕ) : ℝ) = A := by
    have hcount :=
      prefixInternalHitCount_eq data filler x hx hKH hr w
    exact hcount
  have htotalCount :
      C = ((((Finset.range s).filter (stageHit x a w)).card : ℕ) : ℝ) := by
    dsimp [C]
    exact congrArg (fun n : ℕ => (n : ℝ))
      (intervalWordCount_eq_filter_card x a s w)
  have hfilters :=
    filtered_card_bounds_real
      (prefixInternalStartSet (Q := param.blocksPerMacro) param.macroLength param.blockLength
        data.offsets hKH hr)
      (Finset.range s) hsmallSub (stageHit x a w)
  have hA_le_C : A ≤ C := by
    calc
      A = ((((prefixInternalStartSet (Q := param.blocksPerMacro) param.macroLength param.blockLength
          data.offsets hKH hr).filter (stageHit x a w)).card : ℕ) : ℝ) :=
        hgoodCount.symm
      _ ≤ ((((Finset.range s).filter (stageHit x a w)).card : ℕ) : ℝ) :=
        hfilters.1
      _ = C := htotalCount.symm
  have hC_le : C ≤ A + (missing : ℝ) := by
    calc
      C = ((((Finset.range s).filter (stageHit x a w)).card : ℕ) : ℝ) :=
        htotalCount
      _ ≤ ((((prefixInternalStartSet (Q := param.blocksPerMacro) param.macroLength param.blockLength
          data.offsets hKH hr).filter (stageHit x a w)).card : ℕ) : ℝ) +
          ((((Finset.range s).card -
            (prefixInternalStartSet (Q := param.blocksPerMacro) param.macroLength param.blockLength
              data.offsets hKH hr).card : ℕ) : ℕ) : ℝ) :=
        hfilters.2
      _ = A + (missing : ℝ) := by
        rw [hgoodCount, Finset.card_range, hsmallCard]
  have hC_le_expanded :
      C ≤ A + (deficit : ℝ) + (edge : ℝ) := by
    calc
      C ≤ A + (missing : ℝ) := hC_le
      _ = A + (deficit : ℝ) + (edge : ℝ) := by
        rw [hmissingCast]
        ring
  have hAabs :
      |A - (covered : ℝ) * p| ≤ β * (covered : ℝ) := by
    have htyp := prefixTypicalSum_abs data hKH hr hrR w
    simpa [A, covered, blocks, p] using htyp
  have hAlower :
      (covered : ℝ) * p - β * (covered : ℝ) ≤ A := by
    have := (abs_le.mp hAabs).1
    linarith
  have hAupper :
      A ≤ (covered : ℝ) * p + β * (covered : ℝ) := by
    have := (abs_le.mp hAabs).2
    linarith
  have hpNonneg : 0 ≤ p := by
    dsimp [p]
    exact P.wordMass_nonneg (List.ofFn w)
  have hpLe : p ≤ 1 := by
    dsimp [p]
    exact P.wordMass_le_one (List.ofFn w)
  have hdeficitNonneg : 0 ≤ (deficit : ℝ) := Nat.cast_nonneg _
  have hdeficitMulLe : (deficit : ℝ) * p ≤ (deficit : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpLe hdeficitNonneg
    simpa using this
  have hβsNonneg : 0 ≤ β * (s : ℝ) :=
    mul_nonneg hβnonneg (Nat.cast_nonneg s)
  have hupperDev :
      C - (s : ℝ) * p ≤
        4 * β * (s : ℝ) + (param.macroLength : ℝ) := by
    calc
      C - (s : ℝ) * p ≤
          (A + (deficit : ℝ) + (edge : ℝ)) - (s : ℝ) * p :=
        sub_le_sub_right hC_le_expanded _
      _ ≤ (((covered : ℝ) * p + β * (covered : ℝ)) +
          (deficit : ℝ) + (edge : ℝ)) - (s : ℝ) * p := by
        linarith [hAupper]
      _ = β * (covered : ℝ) + (deficit : ℝ) + (edge : ℝ) -
          (deficit : ℝ) * p := by
        rw [hdeficitCast]
        ring
      _ ≤ β * (covered : ℝ) + (deficit : ℝ) + (edge : ℝ) := by
        have hmul : 0 ≤ (deficit : ℝ) * p :=
          mul_nonneg hdeficitNonneg hpNonneg
        linarith
      _ ≤ β * (s : ℝ) +
          (β * (s : ℝ) + (param.macroLength : ℝ)) +
          β * (s : ℝ) := by
        linarith [hβcovered, hdeficitBound, hedgeBound]
      _ ≤ 4 * β * (s : ℝ) + (param.macroLength : ℝ) := by
        linarith
  have hlowerDev :
      (s : ℝ) * p - C ≤
        4 * β * (s : ℝ) + (param.macroLength : ℝ) := by
    calc
      (s : ℝ) * p - C ≤ (s : ℝ) * p - A :=
        sub_le_sub_left hA_le_C _
      _ ≤ (s : ℝ) * p -
          ((covered : ℝ) * p - β * (covered : ℝ)) :=
        sub_le_sub_left hAlower _
      _ = (deficit : ℝ) * p + β * (covered : ℝ) := by
        rw [hdeficitCast]
        ring
      _ ≤ (deficit : ℝ) + β * (s : ℝ) := by
        linarith [hdeficitMulLe, hβcovered]
      _ ≤ (β * (s : ℝ) + (param.macroLength : ℝ)) +
          β * (s : ℝ) := by
        linarith [hdeficitBound]
      _ ≤ 4 * β * (s : ℝ) + (param.macroLength : ℝ) := by
        linarith
  change |C - (s : ℝ) * p| ≤
    4 * β * (s : ℝ) + (param.macroLength : ℝ)
  apply abs_le.mpr
  constructor
  · linarith [hlowerDev]
  · exact hupperDev

end

end Agafonov.Kamae1973
