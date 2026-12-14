/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Joined.Partition
import LeanPool.FPPFluctuations.Curvature.Identity.Freq.ShellGeometry
import Mathlib.Algebra.Field.GeomSum

/-! The geometric sum of normalized clipped lengths in l:geom (pl:3615–3622). -/

public section

namespace FPPCurvature

private theorem joined_sum_dyadic {L D p : ℝ} (hL : 0 < L) (hD : L ≤ D) (hp : 0 < p)
    (K : ℕ) :
    (∑ j ∈ (Finset.range K).filter (fun j => (2 : ℝ) ^ j * L ≤ D),
      ((2 : ℝ) ^ j * L / D) ^ p) ≤ 2 ^ p / (2 ^ p - 1) := by
  let m := Nat.log 2 ⌊D / L⌋₊
  let q := (2 : ℝ) ^ p
  have hD0 := hL.trans_le hD
  have hD' : 1 ≤ D / L := (le_div_iff₀ hL).mpr (by simpa only [one_mul] using hD)
  have hn : ⌊D / L⌋₊ ≠ 0 := by
    have := (Nat.le_floor (by simpa only [Nat.cast_one] using hD') : (1 : ℕ) ≤ ⌊D / L⌋₊)
    omega
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hp
  have hpow : (2 : ℝ) ^ m ≤ D / L := by
    have h := Nat.pow_log_le_self 2 hn
    exact (by exact_mod_cast h : (2 : ℝ) ^ m ≤ (⌊D / L⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hsub : (Finset.range K).filter (fun j => (2 : ℝ) ^ j * L ≤ D) ⊆ Finset.range (m + 1) := by
    intro j hj
    have hh := (le_div_iff₀ hL).mpr (Finset.mem_filter.mp hj).2
    have hh' : (2 : ℕ) ^ j ≤ ⌊D / L⌋₊ := Nat.le_floor (by exact_mod_cast hh)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le Nat.one_lt_two hh'))
  have hfactor (j : ℕ) : ((2 : ℝ) ^ j * L / D) ^ p = (L / D) ^ p * q ^ j := by
    have ht : ((2 : ℝ) ^ j) ^ p = q ^ j := by
      simp only [q, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity), ht, mul_comm]
  have hmul : (L / D) ^ p * q ^ m ≤ 1 := by
    rw [← hfactor]
    exact Real.rpow_le_one (by positivity) ((div_le_one hD0).mpr ((le_div_iff₀ hL).mp hpow)) hp.le
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), ((2 : ℝ) ^ j * L / D) ^ p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (L / D) ^ p * ((q ^ (m + 1) - 1) / (q - 1)) := by
      simp only [hfactor, ← Finset.mul_sum, geom_sum_eq (ne_of_gt hq)]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hq.le)
      rw [pow_succ, mul_sub, ← mul_assoc, mul_one]
      calc
        _ ≤ ((L / D) ^ p * q ^ m) * q := sub_le_self _ (by positivity)
        _ ≤ q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤
          q)

private theorem joined_shell_weight_sum {L D p : ℝ} (hL : 0 < L) (hD : L ≤ D) (hp : 0 < p)
    (K : ℕ) :
    (∑ I ∈ shellIntervals K,
      (if ((I.2 : ℝ) - I.1) * L ≤ D then (max 0 ((((I.2 : ℝ) - I.1) * L) / D)) ^ p else 0)) ≤
      2 + 2 * (2 ^ p / (2 ^ p - 1)) := by
  classical
  have hD0 := hL.trans_le hD
  let weight (I : ℤ × ℤ) := if ((I.2 : ℝ) - I.1) * L ≤ D
    then (max 0 ((((I.2 : ℝ) - I.1) * L) / D)) ^ p else 0
  let f (j : ℕ) : ℤ × ℤ := ((2 : ℤ) ^ j, (2 : ℤ) ^ (j + 1))
  let g (j : ℕ) : ℤ × ℤ := (-(2 : ℤ) ^ (j + 1), -(2 : ℤ) ^ j)
  have hf : Function.Injective f := by
    intro i j h
    exact (pow_right_injective₀ (by decide : (0 : ℤ) < 2) (by decide)) (congrArg Prod.fst h)
  have hg : Function.Injective g := by
    intro i j h
    exact (pow_right_injective₀ (by decide : (0 : ℤ) < 2) (by decide)) (neg_injective (congrArg
      Prod.snd h))
  have hweight (j : ℕ) (I : ℤ × ℤ) (hI : ((I.2 : ℝ) - I.1) = (2 : ℝ) ^ j) :
      weight I = if (2 : ℝ) ^ j * L ≤ D then ((2 ^ j * L) / D) ^ p else 0 := by
    simp only [weight, hI, max_eq_right (show 0 ≤ (2 : ℝ) ^ j * L / D by positivity)]
  have hdyadic (e : ℕ → ℤ × ℤ) (he : Function.Injective e)
      (hlen : ∀ j, ((e j).2 : ℝ) - (e j).1 = (2 : ℝ) ^ j) :
      (∑ I ∈ (Finset.range K).image e, weight I) ≤ 2 ^ p / (2 ^ p - 1) := by
    rw [Finset.sum_image (fun _ _ _ _ h => he h)]
    simp_rw [fun j => hweight j (e j) (hlen j), ← Finset.sum_filter]
    exact joined_sum_dyadic hL hD hp K
  have h₁ := hdyadic f hf (fun j => by dsimp [f]; push_cast; rw [pow_succ]; ring)
  have h₂ := hdyadic g hg (fun j => by dsimp [g]; push_cast; rw [pow_succ]; ring)
  have hb (I : ℤ × ℤ) (hI : ((I.2 : ℝ) - I.1) = 1) : weight I ≤ 1 := by
    simp only [weight, hI, one_mul, ite_eq_left hD]
    rw [max_eq_right (show (0 : ℝ) ≤ L / D by positivity)]
    exact Real.rpow_le_one (by positivity) ((div_le_one hD0).mpr hD) hp.le
  have hc : (∑ I ∈ ({(0, 1), (-1, 0)} : Finset (ℤ × ℤ)), weight I) ≤ 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    have hI := hb (0, 1) (by norm_num)
    have hJ := hb (-1, 0) (by norm_num)
    linarith only [hI, hJ]
  have hn (I : ℤ × ℤ) : 0 ≤ weight I := by
    dsimp [weight]
    split
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_rfl
  change (∑ I ∈ ((({(0, 1), (-1, 0)} : Finset (ℤ × ℤ)) ∪ (Finset.range K).image f) ∪
    (Finset.range K).image g), weight I) ≤ _
  have hsum (A B : Finset (ℤ × ℤ)) :
      (∑ I ∈ A ∪ B, weight I) ≤ (∑ I ∈ A, weight I) + ∑ I ∈ B, weight I := by
    have hh := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := weight)
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun I _ => hn I)).trans_eq hh
  have hsum₁ := hsum ({(0, 1), (-1, 0)} : Finset (ℤ × ℤ)) ((Finset.range K).image f)
  have hsum₂ := hsum (({(0, 1), (-1, 0)} : Finset (ℤ × ℤ)) ∪ (Finset.range K).image f)
    ((Finset.range K).image g)
  linarith only [h₁, h₂, hc, hsum₁, hsum₂]

/-- At most two shells are clipped, one at each endpoint. All the remaining
shells form two geometric sequences of lengths with at most two central terms. -/
theorem joined_geometric_sum {K L : ℕ} {a b : ℤ} {D p : ℝ} (hL : (0 : ℝ) < L)
    (hD : (L : ℝ) ≤ D) (hwindow : ((b : ℝ) - a) * L ≤ D) (hp : 0 < p) :
    (∑ I ∈ joinedShellPieces K a b, (joinedPieceLength L a b I / D) ^ p) ≤
      4 + 2 * (2 ^ p / (2 ^ p - 1)) := by
  classical
  let S := joinedShellPieces K a b
  let R := S.filter fun I => I.1 < a
  let Q := S.filter fun I => b < I.2
  let W := (S \ R) \ Q
  let w (I : ℤ × ℤ) := (joinedPieceLength L a b I / D) ^ p
  have hw (I : ℤ × ℤ) (hI : I ∈ S) : 0 ≤ w I ∧ w I ≤ 1 := by
    have hD0 := hL.trans_le hD
    have h₀ : 0 ≤ joinedPieceLength L a b I / D :=
      div_nonneg (hL.le.trans (joinedPieceLength_ge hI)) hD0.le
    exact ⟨Real.rpow_nonneg h₀ _, Real.rpow_le_one h₀
      ((div_le_one hD0).mpr ((joinedPieceLength_le I).1.trans hwindow)) hp.le⟩
  have hR : R.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro I hI J hJ
    obtain ⟨hI, hIa⟩ := Finset.mem_filter.mp hI
    obtain ⟨hJ, hJa⟩ := Finset.mem_filter.mp hJ
    obtain ⟨hI, hIi⟩ := joinedShellPieces_mem.mp hI
    obtain ⟨hJ, hJj⟩ := joinedShellPieces_mem.mp hJ
    by_contra hne
    rcases freq_shellIntervals_disjoint hI hJ hne with hh | hh
    · exact (not_lt_of_ge ((le_max_left ..).trans (hIi.le.trans (min_le_right ..))))
        (lt_of_le_of_lt hh hJa)
    · exact (not_lt_of_ge ((le_max_left ..).trans (hJj.le.trans (min_le_right ..))))
        (lt_of_le_of_lt hh hIa)
  have hQ : Q.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro I hI J hJ
    obtain ⟨hI, hbI⟩ := Finset.mem_filter.mp hI
    obtain ⟨hJ, hbJ⟩ := Finset.mem_filter.mp hJ
    obtain ⟨hI, hIi⟩ := joinedShellPieces_mem.mp hI
    obtain ⟨hJ, hJj⟩ := joinedShellPieces_mem.mp hJ
    by_contra hne
    rcases freq_shellIntervals_disjoint hI hJ hne with hh | hh
    · exact (not_lt_of_ge ((le_max_right ..).trans (hJj.le.trans (min_le_left ..))))
        (hbI.trans_le hh)
    · exact (not_lt_of_ge ((le_max_right ..).trans (hIi.le.trans (min_le_left ..))))
        (hbJ.trans_le hh)
  have hcard (s : Finset (ℤ × ℤ)) (hs : s ⊆ S) (hn : s.card ≤ 1) :
      (∑ I ∈ s, w I) ≤ 1 := by
    calc
      _ ≤ ∑ _ ∈ s, (1 : ℝ) := Finset.sum_le_sum fun I hI => (hw I (hs hI)).2
      _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using (by exact_mod_cast hn :
      (s.card : ℝ) ≤ 1)
  have hW (I : ℤ × ℤ) (hi : I ∈ W) :
      w I = if ((I.2 : ℝ) - I.1) * L ≤ D then (max 0 ((((I.2 : ℝ) - I.1) * L) / D)) ^ p else 0 := by
    obtain ⟨hi', hIQ⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨hI, hIR⟩ := Finset.mem_sdiff.mp hi'
    have hleft : a ≤ I.1 := le_of_not_gt fun h => hIR (Finset.mem_filter.mpr ⟨hI, h⟩)
    have hright : I.2 ≤ b := le_of_not_gt fun h => hIQ (Finset.mem_filter.mpr ⟨hI, h⟩)
    have hh : joinedPieceLength L a b I = ((I.2 : ℝ) - I.1) * L := by
      simp only [joinedPieceLength, max_eq_right hleft, min_eq_right hright, Int.cast_sub]
    have hlen : ((I.2 : ℝ) - I.1) * L ≤ D := hh ▸ (joinedPieceLength_le I).1.trans hwindow
    have hn : (0 : ℝ) ≤ (((I.2 : ℝ) - I.1) * L) / D := by
      rw [← hh]
      exact div_nonneg (hL.le.trans (joinedPieceLength_ge hI)) (hL.le.trans hD)
    rw [ite_eq_left hlen, max_eq_right hn]
    exact congrArg (fun x : ℝ => (x / D) ^ p) hh
  have hfull : (∑ I ∈ W, w I) ≤ 2 + 2 * (2 ^ p / (2 ^ p - 1)) := by
    rw [Finset.sum_congr rfl hW]
    apply le_trans _ (joined_shell_weight_sum hL hD hp K)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun I hI => (joinedShellPieces_mem.mp
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hI).1).1).1
    · intro I _ _
      split
      · exact Real.rpow_nonneg (le_max_left ..) _
      · exact le_rfl
  have hRs : R ⊆ S := Finset.filter_subset _ _
  have hQs : (S \ R) ∩ Q ⊆ S := fun _ h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
  have hQcard := (Finset.card_le_card (Finset.inter_subset_right : (S \ R) ∩ Q ⊆ Q)).trans hQ
  have hr := hcard R hRs hR
  have hq := hcard ((S \ R) ∩ Q) hQs hQcard
  have hs₁ := Finset.sum_sdiff (f := w) hRs
  have hs₂ := Finset.sum_sdiff (f := w) (Finset.inter_subset_left : (S \ R) ∩ Q ⊆ S \ R)
  have he : (S \ R) \ ((S \ R) ∩ Q) = W := by
    ext I
    simp only [W, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [he] at hs₂
  change ∑ I ∈ S, w I ≤ _
  linarith only [hs₁, hs₂, hr, hq, hfull]

end FPPCurvature
