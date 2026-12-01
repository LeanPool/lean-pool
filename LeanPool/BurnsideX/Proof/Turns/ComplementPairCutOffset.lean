/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.CertificationCoupledCoreCuts
public import LeanPool.BurnsideX.Proof.Turns.RelatorPrefixClassInjectivity
public import LeanPool.BurnsideX.Proof.Turns.InversePeriodPhase
public import LeanPool.BurnsideX.ART.Word.PeriodicPrefixSplice

/-! # The exact cut offset of an actual forward and return diagram -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Forward and return diagrams for the same positioned pair have the same
removed-minus-prolonged left offset. Both signed walks are padded and placed
on one actual old-canonical periodic ray before prefix-class injectivity;
there is no assertion of reciprocity of two different facing labels. -/
theorem rank_complement_pair_return_cut_offset_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 2 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a b : FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (K J : ℕ)
    (hx : x.2.1 <+: (List.replicate K a.toWord).flatten)
    (hy : y.2.1 <+: (List.replicate J b.toWord).flatten)
    (hxN : x.2.1.length ≤ n * a.toWord.length)
    (hyN : y.2.1.length ≤ n * b.toWord.length)
    (hperiod : a.toWord.length = b.toWord.length)
    (pF d₁F d₂F d₃F eF : FreeGroup (Fin m))
    (midF tailF remF capF rightF : List (Fin m × Bool))
    (hF : RankComplementDiagramHypotheses m n r x.1
      ((a ^ n)⁻¹ * FreeGroup.mk x.2.1).toWord B pF d₁F d₂F d₃F eF b midF tailF y a.toWord.length)
    (hremF : remF = d₂F.toWord)
    (hcapF : y.1 ++ capF = pF.toWord ++ d₃F.toWord)
    (hbodyF : y.2.1 = capF ++ midF ++ rightF)
    (hlongF : a.toWord.length ≤ midF.length)
    (pR d₁R d₂R d₃R eR : FreeGroup (Fin m))
    (midR tailR remR capR rightR : List (Fin m × Bool))
    (hR : RankComplementDiagramHypotheses m n r y.1
      ((b ^ n)⁻¹ * FreeGroup.mk y.2.1).toWord A pR d₁R d₂R d₃R eR a midR tailR x b.toWord.length)
    (hremR : remR = d₂R.toWord)
    (hcapR : x.1 ++ capR = pR.toWord ++ d₃R.toWord)
    (hbodyR : x.2.1 = capR ++ midR ++ rightR)
    (hlongR : b.toWord.length ≤ midR.length) :
    remF.length + capR.length = remR.length + capF.length := by
  classical
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  let ai := a⁻¹
  let bi := b⁻¹
  let gF := FreeGroup.mk remF * (FreeGroup.mk capF)⁻¹
  let gR := FreeGroup.mk remR * (FreeGroup.mk capR)⁻¹
  have hai : ai ^ n ∈ relators n r := by
    simpa only [ai, inv_pow] using relators_inv_of_core n r (by omega) (by omega) hprev (a ^ n) ha
  have hbi : bi ^ n ∈ relators n r := by
    simpa only [bi, inv_pow] using relators_inv_of_core n r (by omega) (by omega) hprev (b ^ n) hb
  have haprop := root_properties_of_pow_mem_relators n r (by omega) (by omega) a ha
  have hbprop := root_properties_of_pow_mem_relators n r (by omega) (by omega) b hb
  have haiprop := root_properties_of_pow_mem_relators n r (by omega) (by omega) ai hai
  have hbiprop := root_properties_of_pow_mem_relators n r (by omega) (by omega) bi hbi
  have hapos : ai.toWord ≠ [] := fun hz => haiprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hbpos : bi.toWord ≠ [] := fun hz => hbiprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have ha0 : a.toWord ≠ [] := fun hz => haprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hb0 : b.toWord ≠ [] := fun hz => hbprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz)
  have hlenF : ai.toWord.length = b.toWord.length := by
    simpa only [ai, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hperiod
  have hlenR : bi.toWord.length = a.toWord.length := by
    simpa only [bi, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hperiod.symm
  have hrawF := (complement_prefix_and_length a haprop.2 n x.2.1 K hx hxN
    ((a ^ n)⁻¹ * FreeGroup.mk x.2.1) rfl).1
  have hrawR := (complement_prefix_and_length b hbprop.2 n y.2.1 J hy hyN
    ((b ^ n)⁻¹ * FreeGroup.mk y.2.1) rfl).1
  have hXF : remF ++ midF <+: (List.replicate n ai.toWord).flatten := by
    apply (show remF ++ midF <+: ((a ^ n)⁻¹ * FreeGroup.mk x.2.1).toWord from
      ⟨eF.toWord, by simpa only [hremF] using hF.raw.symm⟩).trans
    simpa only [ai, FreeGroup.toWord_inv] using hrawF
  have hXR : remR ++ midR <+: (List.replicate n bi.toWord).flatten := by
    apply (show remR ++ midR <+: ((b ^ n)⁻¹ * FreeGroup.mk y.2.1).toWord from
      ⟨eR.toWord, by simpa only [hremR] using hR.raw.symm⟩).trans
    simpa only [bi, FreeGroup.toWord_inv] using hrawR
  have hCF : capF ++ midF <+: (List.replicate J b.toWord).flatten :=
    (show capF ++ midF <+: y.2.1 from ⟨rightF, hbodyF.symm⟩).trans hy
  have hCR : capR ++ midR <+: (List.replicate K a.toWord).flatten :=
    (show capR ++ midR <+: x.2.1 from ⟨rightR, hbodyR.symm⟩).trans hx
  have conjugacy (u v : FreeGroup (Fin m)) (U C M : List (Fin m × Bool))
      (I L : ℕ) (hu : u.toWord ≠ []) (hv : v.toWord ≠ [])
      (hlen : u.toWord.length = v.toWord.length)
      (hU : U ++ M <+: (List.replicate I u.toWord).flatten)
      (hC : C ++ M <+: (List.replicate L v.toWord).flatten)
      (hlong : u.toWord.length ≤ M.length) (Q : ℕ) :
      (FreeGroup.mk U * (FreeGroup.mk C)⁻¹) * v ^ Q =
        u ^ Q * (FreeGroup.mk U * (FreeGroup.mk C)⁻¹) := by
    have hphase : u.toWord.rotate U.length = v.toWord.rotate C.length :=
      eq_of_equal_length_periodic_prefixes _ _ M I L
        (prefix_rotated_period_after_cut u.toWord U M I hU)
        (prefix_rotated_period_after_cut v.toWord C M L hC)
        (by simpa only [List.length_rotate] using hlen)
        (by simpa only [List.length_rotate] using hlong)
    have hPu := conjugate_pow_by_periodic_prefix u hu U I
      ((List.prefix_append U M).trans hU) Q
    have hPc := conjugate_pow_by_periodic_prefix v hv C L
      ((List.prefix_append C M).trans hC) Q
    have hsame : (FreeGroup.mk U)⁻¹ * u ^ Q * FreeGroup.mk U =
        (FreeGroup.mk C)⁻¹ * v ^ Q * FreeGroup.mk C := by rw [hPu, hPc, hphase]
    calc
      _ = FreeGroup.mk U * ((FreeGroup.mk C)⁻¹ * v ^ Q * FreeGroup.mk C) *
          (FreeGroup.mk C)⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = FreeGroup.mk U * ((FreeGroup.mk U)⁻¹ * u ^ Q * FreeGroup.mk U) *
          (FreeGroup.mk C)⁻¹ := by rw [← hsame]
      _ = _ := by simp only [mul_assoc, mul_inv_cancel_left]
  have hconjF (Q : ℕ) : gF * b ^ Q = ai ^ Q * gF :=
    conjugacy ai b remF capF midF n J hapos hb0 hlenF hXF hCF
      (by simpa only [ai, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlongF) Q
  have hconjR (Q : ℕ) : gR * a ^ Q = bi ^ Q * gR :=
    conjugacy bi a remR capR midR n K hbpos ha0 hlenR hXR hCR
      (by simpa only [bi, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlongR) Q
  have hnil : FreeGroup.mk ([] : List (Fin m × Bool)) = 1 := rfl
  have hformulaF := rank_complement_diagram_relative_core_cut_coset hF remF capF [] [] hremF hcapF
  have hformulaR := rank_complement_diagram_relative_core_cut_coset hR remR capR [] [] hremR hcapR
  have hclassF : f gF = (f (FreeGroup.mk x.1))⁻¹ * f (FreeGroup.mk y.1) := by
    simpa only [gF, List.append_nil, hnil, map_one, inv_one, one_mul, mul_one,
      map_mul, map_inv] using hformulaF.symm
  have hclassR : f gR = (f (FreeGroup.mk y.1))⁻¹ * f (FreeGroup.mk x.1) := by
    simpa only [gR, List.append_nil, hnil, map_one, inv_one, one_mul, mul_one,
      map_mul, map_inv] using hformulaR.symm
  have hclass : f gF = (f gR)⁻¹ := by rw [hclassF, hclassR, mul_inv_rev, inv_inv]
  obtain ⟨NF, LF, wF, hwF, hgroupF, hlengthF⟩ :=
    exists_padded_periodic_prefix_of_common_middle ai.toWord b.toWord remF capF [] midF
      n J 0 hapos hlenF hXF hCF (by simp) (by
        simpa only [ai, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlongF)
  obtain ⟨NR, LR, wR, hwR, hgroupR, hlengthR⟩ :=
    exists_padded_periodic_prefix_of_common_middle bi.toWord a.toWord remR capR [] midR
      n K 0 hbpos hlenR hXR hCR (by simp) (by
        simpa only [bi, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hlongR)
  have hgF : ai ^ NF * gF = FreeGroup.mk wF := by
    simpa only [FreeGroup.mk_toWord, hnil, mul_one, gF, mul_assoc] using hgroupF
  have hgR : bi ^ NR * gR = FreeGroup.mk wR := by
    simpa only [FreeGroup.mk_toWord, hnil, mul_one, gR, mul_assoc] using hgroupR
  have hbase : gR⁻¹ * bi * gR = a := by
    have h := hconjR 1
    simp only [pow_one] at h
    rw [mul_assoc, ← h, inv_mul_cancel_left]
  have hpowerCancel : (bi ^ NR)⁻¹ * bi * bi ^ NR = bi := by
    have hcomm := (Commute.pow_pow_self bi NR 1).inv_left.eq
    simp only [pow_one] at hcomm
    rw [hcomm, mul_assoc, inv_mul_cancel, mul_one]
  have hrootEnd : (FreeGroup.mk wR)⁻¹ * bi * FreeGroup.mk wR = a := by
    rw [← hgR, mul_inv_rev]
    calc
      _ = gR⁻¹ * ((bi ^ NR)⁻¹ * bi * bi ^ NR) * gR := by simp only [mul_assoc]
      _ = _ := by rw [hpowerCancel, hbase]
  obtain ⟨_, _, ⟨LI, hInv⟩, _⟩ := inverse_rank_fractional_period_properties
    m n hm hn hbound r (by omega) hprev bi hbi wR LR hwR
  have hrootInv : (FreeGroup.mk wR)⁻¹ * bi⁻¹ * FreeGroup.mk wR = ai := by
    simpa only [ai, mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hrootEnd
  rw [hrootInv] at hInv
  have hreverseClass : f (FreeGroup.mk (FreeGroup.invRev wR)) = f (ai ^ NR * gF) := by
    calc
      _ = f (gR⁻¹ * b ^ NR) := by
        rw [← FreeGroup.inv_mk, ← hgR, mul_inv_rev]
        simp only [bi, inv_pow, inv_inv]
      _ = f gF * f (b ^ NR) := by rw [map_mul, map_inv, ← hclass]
      _ = f (gF * b ^ NR) := (map_mul f _ _).symm
      _ = _ := congrArg f (hconjF NR)
  let PF := (List.replicate NR ai.toWord).flatten ++ wF
  let PR := (List.replicate NF ai.toWord).flatten ++ FreeGroup.invRev wR
  have hPF : PF <+: (List.replicate (NR + LF) ai.toWord).flatten := by
    dsimp only [PF]
    rw [List.replicate_add, List.flatten_append]
    exact (List.prefix_append_right_inj _).mpr hwF
  have hPR : PR <+: (List.replicate (NF + LI) ai.toWord).flatten := by
    dsimp only [PR]
    rw [List.replicate_add, List.flatten_append]
    exact (List.prefix_append_right_inj _).mpr hInv
  have hPFclass : f (FreeGroup.mk PF) = f ai ^ (NR + NF) * f gF := by
    dsimp only [PF]
    rw [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, map_mul,
      ← hgF, map_mul, map_pow, map_pow, pow_add, mul_assoc]
  have hPRclass : f (FreeGroup.mk PR) = f ai ^ (NF + NR) * f gF := by
    dsimp only [PR]
    rw [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, map_mul,
      hreverseClass, map_mul, map_pow, map_pow, pow_add, mul_assoc]
  have hsame : PF = PR := rank_new_relator_periodic_prefix_eq_of_coset_eq
    m n hm hn hbound r hr (hprev (r - 1) le_rfl) ai hai PF PR (NR + LF) (NF + LI)
      hPF hPR (by rw [hPFclass, hPRclass, Nat.add_comm NR NF])
  have hlength := congrArg List.length hsame
  simp only [PF, PR, List.length_append, FreeGroup.invRev_length,
    PowerRemainder.length_flatten_replicate] at hlength
  simp only [List.length_nil, Nat.add_zero, ai, bi, FreeGroup.toWord_inv,
    FreeGroup.invRev_length, ← hperiod] at hlengthF hlengthR hlength
  omega

end BurnsideX.Proof
