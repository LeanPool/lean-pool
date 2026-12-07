/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.LimitProfiles
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.PaintingSchedule
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.FiniteLawCalculus
public import Mathlib.Data.Nat.Nth

/-!
# Fast endpoint extraction inside a limit profile

An infinite set of profile cutoffs is enumerated increasingly.  Coordinatewise
profile convergence gives finite `L¹` convergence at each predetermined block
length, while an Archimedean threshold enforces all stage-growth, macroblock,
and look-ahead requirements.  This is the endpoint extraction in Kamae
(1973), Section 3.5.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Filter Topology

noncomputable section

/-- Restricting profile convergence to a cofinal sequence whose values remain
in the profile set preserves every block-coordinate limit.  This is the
subsequence step used in Kamae (1973), Section 3.5. -/
theorem IsLimitProfile.tendsto_comp_of_mem
    {C : Type*} [Fintype C] [DecidableEq C]
    {x : ℕ → C} {S : Set ℕ} {μ : BlockFamily C}
    (hprofile : IsLimitProfile x S μ)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hmem : ∀ k, N k ∈ S) (n : ℕ) (w : Fin n → C) :
    Tendsto (fun k => empiricalLaw x (N k) n w)
      atTop (𝓝 (μ.law n w)) := by
  apply (hprofile.2 n w).comp
  exact tendsto_inf.2
    ⟨hN, tendsto_principal.2 (Eventually.of_forall hmem)⟩

/-- A macroblock has positive length for every painting-parameter package. -/
private theorem paintingMacroLength_pos
    {b : ℕ} {P : LetterDistribution b} {R : ℕ} {β : ℝ}
    (param : PaintingParameters P R β) :
    0 < param.macroLength := by
  rw [param.macro_eq]
  have hblocks : 0 < param.blocksPerMacro :=
    lt_of_lt_of_le (by norm_num) param.two_le_blocksPerMacro
  have hlength : 0 < param.blockLength :=
    lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength
  exact Nat.mul_pos hblocks hlength

/-- A positive real tolerance admits a positive natural denominator making a
fixed natural numerator small. -/
private theorem exists_positive_ratio_cutoff
    (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ (A : ℝ) / (N : ℝ) ≤ ε := by
  let target : ℝ := max 0 ((A : ℝ) / ε)
  obtain ⟨N, hNtarget⟩ := exists_nat_gt target
  have hNreal : (0 : ℝ) < (N : ℝ) :=
    (le_max_left (0 : ℝ) ((A : ℝ) / ε)).trans_lt hNtarget
  have hNpos : 0 < N := Nat.cast_pos.mp hNreal
  have hquot : (A : ℝ) / ε < (N : ℝ) :=
    (le_max_right (0 : ℝ) ((A : ℝ) / ε)).trans_lt hNtarget
  have hmul : (A : ℝ) < (N : ℝ) * ε :=
    (div_lt_iff₀ hε).mp hquot
  have hratio : (A : ℝ) / (N : ℝ) < ε := by
    apply (div_lt_iff₀ hNreal).2
    simpa [mul_comm] using hmul
  exact ⟨N, hNpos, hratio.le⟩

/-- One natural lower bound simultaneously enforces the endpoint inequalities
needed at a single stage of Kamae (1973), Section 3.5. -/
private theorem exists_endpoint_bounds
    (a H M Mnext : ℕ) {ε δ η : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η)
    (hM : 0 < M) :
    ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
      a < b ∧
      (a : ℝ) / (b : ℝ) ≤ ε ∧
      H ≤ (b - a) / M ∧
      (M : ℝ) / ((b - a : ℕ) : ℝ) ≤ δ ∧
      (Mnext : ℝ) / (b : ℝ) ≤ η := by
  let target : ℝ :=
    max (a : ℝ)
      (max ((a + H * M : ℕ) : ℝ)
        (max ((a : ℝ) / ε)
          (max ((a : ℝ) + (M : ℝ) / δ)
            ((Mnext : ℝ) / η))))
  obtain ⟨B, hBtarget⟩ := exists_nat_gt target
  refine ⟨B, ?_⟩
  intro b hBb
  have htargetb : target < (b : ℝ) :=
    hBtarget.trans_le (Nat.cast_le.mpr hBb)
  have haTarget : (a : ℝ) ≤ target := by
    simp [target]
  have hsumTarget : ((a + H * M : ℕ) : ℝ) ≤ target := by
    simp [target]
  have hratioTarget : (a : ℝ) / ε ≤ target := by
    simp [target]
  have hgapTarget : (a : ℝ) + (M : ℝ) / δ ≤ target := by
    simp [target]
  have hnextTarget : (Mnext : ℝ) / η ≤ target := by
    simp [target]
  have habReal : (a : ℝ) < (b : ℝ) :=
    haTarget.trans_lt htargetb
  have hab : a < b := Nat.cast_lt.mp habReal
  have hbpos : 0 < b := (Nat.zero_le a).trans_lt hab
  have hbReal : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hbpos
  have hratioQuot : (a : ℝ) / ε < (b : ℝ) :=
    hratioTarget.trans_lt htargetb
  have hratioMul : (a : ℝ) < (b : ℝ) * ε :=
    (div_lt_iff₀ hε).mp hratioQuot
  have hratio : (a : ℝ) / (b : ℝ) ≤ ε := by
    apply le_of_lt
    apply (div_lt_iff₀ hbReal).2
    simpa [mul_comm] using hratioMul
  have hsumReal : ((a + H * M : ℕ) : ℝ) < (b : ℝ) :=
    hsumTarget.trans_lt htargetb
  have hsumNat : a + H * M < b := Nat.cast_lt.mp hsumReal
  have hmulNat : H * M ≤ b - a := by
    omega
  have hcount : H ≤ (b - a) / M :=
    (Nat.le_div_iff_mul_le hM).2 hmulNat
  have hgapQuot :
      (M : ℝ) / δ < (b : ℝ) - (a : ℝ) := by
    have hgap := hgapTarget.trans_lt htargetb
    linarith
  have hgapMul :
      (M : ℝ) < ((b : ℝ) - (a : ℝ)) * δ :=
    (div_lt_iff₀ hδ).mp hgapQuot
  have hsubpos : 0 < b - a := Nat.sub_pos_of_lt hab
  have hsubReal : (0 : ℝ) < ((b - a : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hsubpos
  have hgapRatio :
      (M : ℝ) / ((b - a : ℕ) : ℝ) ≤ δ := by
    apply le_of_lt
    apply (div_lt_iff₀ hsubReal).2
    simpa [Nat.cast_sub hab.le, mul_comm] using hgapMul
  have hnextQuot : (Mnext : ℝ) / η < (b : ℝ) :=
    hnextTarget.trans_lt htargetb
  have hnextMul : (Mnext : ℝ) < (b : ℝ) * η :=
    (div_lt_iff₀ hη).mp hnextQuot
  have hnextRatio : (Mnext : ℝ) / (b : ℝ) ≤ η := by
    apply le_of_lt
    apply (div_lt_iff₀ hbReal).2
    simpa [mul_comm] using hnextMul
  exact ⟨hab, hratio, hcount, hgapRatio, hnextRatio⟩

/-- An infinite profile set contains a strictly increasing endpoint sequence
meeting the predetermined accuracy, growth, macroblock, and look-ahead bounds
of Kamae (1973), Section 3.5. -/
theorem exists_fastProfileEndpoints {b : ℕ}
    (P : LetterDistribution b)
    {t : ℕ → Bool} {S : Set ℕ} {μ : BlockFamily Bool}
    (hprofile : IsLimitProfile t S μ) :
    ∃ N : ℕ → ℕ,
      StrictMono N ∧
      (∀ k, N (k + 1) ∈ S) ∧
      (∀ k, 0 < N k) ∧
      (∀ k,
        finiteLOne
          (empiricalLaw t (N (k + 1))
            (stageParameters P k).blockLength)
          (μ.law (stageParameters P k).blockLength) ≤
            paintingTolerance k / 8) ∧
      (∀ k,
        (N k : ℝ) / (N (k + 1) : ℝ) ≤
          paintingTolerance k / 16) ∧
      (∀ k,
        (stageParameters P k).minMacroblocks ≤
          (N (k + 1) - N k) /
            (stageParameters P k).macroLength) ∧
      (∀ k,
        ((stageParameters P k).macroLength : ℝ) /
            ((N (k + 1) - N k : ℕ) : ℝ) ≤
          paintingTolerance k) ∧
      (∀ k,
        ((stageParameters P k).macroLength : ℝ) / (N k : ℝ) ≤
          paintingTolerance k) := by
  classical
  have hset : {N : ℕ | N ∈ S}.Infinite := by
    simpa using hprofile.1
  let enum : ℕ → ℕ := Nat.nth (fun N => N ∈ S)
  have henum_mono : StrictMono enum := by
    dsimp [enum]
    exact Nat.nth_strictMono hset
  have henum_top : Tendsto enum atTop atTop :=
    henum_mono.tendsto_atTop
  have henum_mem (j : ℕ) : enum j ∈ S := by
    dsimp [enum]
    exact Nat.nth_mem_of_infinite hset j
  obtain ⟨Nzero, hNzeroPos, hNzeroScale⟩ :=
    exists_positive_ratio_cutoff
      (stageParameters P 0).macroLength
      (paintingTolerance_pos 0)
  have hnext (k a : ℕ) :
      ∃ c : ℕ,
        a < c ∧
        c ∈ S ∧
        finiteLOne
          (empiricalLaw t c (stageParameters P k).blockLength)
          (μ.law (stageParameters P k).blockLength) ≤
            paintingTolerance k / 8 ∧
        (a : ℝ) / (c : ℝ) ≤ paintingTolerance k / 16 ∧
        (stageParameters P k).minMacroblocks ≤
          (c - a) / (stageParameters P k).macroLength ∧
        ((stageParameters P k).macroLength : ℝ) /
            ((c - a : ℕ) : ℝ) ≤ paintingTolerance k ∧
        ((stageParameters P (k + 1)).macroLength : ℝ) /
            (c : ℝ) ≤ paintingTolerance (k + 1) := by
    have hcoordinate (w : Fin (stageParameters P k).blockLength → Bool) :
        Tendsto
          (fun j => empiricalLaw t (enum j)
            (stageParameters P k).blockLength w)
          atTop
          (𝓝 (μ.law (stageParameters P k).blockLength w)) :=
      IsLimitProfile.tendsto_comp_of_mem hprofile henum_top henum_mem
        (stageParameters P k).blockLength w
    have hlone :
        Tendsto
          (fun j =>
            finiteLOne
              (empiricalLaw t (enum j)
                (stageParameters P k).blockLength)
              (μ.law (stageParameters P k).blockLength))
          atTop (𝓝 0) :=
      tendsto_finiteLOne_zero hcoordinate
    have haccuracy :
        ∀ᶠ j in atTop,
          finiteLOne
              (empiricalLaw t (enum j)
                (stageParameters P k).blockLength)
              (μ.law (stageParameters P k).blockLength) ≤
            paintingTolerance k / 8 := by
      have haccuracyLt :
          ∀ᶠ j in atTop,
            finiteLOne
                (empiricalLaw t (enum j)
                  (stageParameters P k).blockLength)
                (μ.law (stageParameters P k).blockLength) <
              paintingTolerance k / 8 :=
        (tendsto_order.1 hlone).2 _
          (div_pos (paintingTolerance_pos k) (by norm_num))
      exact haccuracyLt.mono fun _ h => h.le
    obtain ⟨B, hB⟩ :=
      exists_endpoint_bounds
        a
        (stageParameters P k).minMacroblocks
        (stageParameters P k).macroLength
        (stageParameters P (k + 1)).macroLength
        (div_pos (paintingTolerance_pos k) (by norm_num : (0 : ℝ) < 16))
        (paintingTolerance_pos k)
        (paintingTolerance_pos (k + 1))
        (paintingMacroLength_pos (stageParameters P k))
    have hlarge : ∀ᶠ j in atTop, B ≤ enum j := by
      simpa only [Set.mem_Ici] using
        henum_top.eventually (Ici_mem_atTop B)
    rcases eventually_atTop.1 (haccuracy.and hlarge) with ⟨J, hJ⟩
    rcases hJ J le_rfl with ⟨haccurate, hBJ⟩
    rcases hB (enum J) hBJ with
      ⟨hincrease, hratio, hmacroblocks, hmacro, hlookahead⟩
    exact ⟨enum J, hincrease, henum_mem J, haccurate, hratio,
      hmacroblocks, hmacro, hlookahead⟩
  choose endpoint hendpoint_spec using hnext
  let N : ℕ → ℕ := fun n =>
    Nat.recOn n Nzero (fun k a => endpoint k a)
  have hNzero : N 0 = Nzero := rfl
  have hNsucc (k : ℕ) : N (k + 1) = endpoint k (N k) := by
    rfl
  have hmono : StrictMono N := by
    refine strictMono_nat_of_lt_succ ?_
    intro k
    rw [hNsucc]
    exact (hendpoint_spec k (N k)).1
  have hpositive : ∀ k, 0 < N k := by
    intro k
    have hzeroPos : 0 < N 0 := by
      rw [hNzero]
      exact hNzeroPos
    exact hzeroPos.trans_le (hmono.monotone (Nat.zero_le k))
  refine ⟨N, hmono, ?_, hpositive, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rcases hendpoint_spec k (N k) with
      ⟨_, hmember, _, _, _, _, _⟩
    rw [hNsucc]
    exact hmember
  · intro k
    rcases hendpoint_spec k (N k) with
      ⟨_, _, haccurate, _, _, _, _⟩
    rw [hNsucc]
    exact haccurate
  · intro k
    rcases hendpoint_spec k (N k) with
      ⟨_, _, _, hratio, _, _, _⟩
    rw [hNsucc]
    exact hratio
  · intro k
    rcases hendpoint_spec k (N k) with
      ⟨_, _, _, _, hmacroblocks, _, _⟩
    rw [hNsucc]
    exact hmacroblocks
  · intro k
    rcases hendpoint_spec k (N k) with
      ⟨_, _, _, _, _, hmacro, _⟩
    rw [hNsucc]
    exact hmacro
  · intro k
    cases k with
    | zero =>
        rw [hNzero]
        exact hNzeroScale
    | succ k =>
        rcases hendpoint_spec k (N k) with
          ⟨_, _, _, _, _, _, hlookahead⟩
        rw [hNsucc]
        exact hlookahead

end

end Agafonov.Kamae1973
