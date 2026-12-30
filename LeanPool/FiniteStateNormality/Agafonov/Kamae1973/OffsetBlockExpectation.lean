/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.OffsetBlockGeometry

/-!
# Averaging offset block laws

Averaging the selected-block empirical law over all offset choices gives the
empirical law on the complete macroblock cores. Restricting a stage interval
to those core starts changes the empirical law by at most twice the deleted
relative mass. These are the offset-averaging and deletion estimates in
Kamae (1973), Theorem 3, finite painting lemmas 8–10.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open scoped BigOperators

noncomputable section

/-- Uniform average over all choices of one length-`L` offset in each of `H`
macroblocks, as used in Kamae (1973), Theorem 3, finite painting lemmas 8–10. -/
noncomputable def offsetAverage {H L : ℕ}
    (F : (Fin H → Fin L) → ℝ) : ℝ :=
  (∑ offset, F offset) /
    (Fintype.card (Fin H → Fin L) : ℝ)

private def functionAtEquiv {H L : ℕ} (i : Fin H) :
    (Fin H → Fin L) ≃
      Fin L × ({j : Fin H // j ≠ i} → Fin L) where
  toFun f := (f i, fun j => f j.val)
  invFun z j := if h : j = i then z.1 else z.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  right_inv z := by
    apply Prod.ext
    · simp
    · funext j
      simp [j.property]

private theorem offsetAverage_coordinate {H L : ℕ}
    (hL : 0 < L) (i : Fin H) (f : Fin L → ℝ) :
    offsetAverage (fun offset => f (offset i)) =
      (∑ r : Fin L, f r) / (L : ℝ) := by
  classical
  let Rest := {j : Fin H // j ≠ i} → Fin L
  let : Nonempty Rest := ⟨fun _ => ⟨0, hL⟩⟩
  have hrestNat : Fintype.card Rest ≠ 0 := Fintype.card_ne_zero
  have hrest : (Fintype.card Rest : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hrestNat
  have hLreal : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hsum :
      (∑ offset : Fin H → Fin L, f (offset i)) =
        (Fintype.card Rest : ℝ) * ∑ r : Fin L, f r := by
    calc
      (∑ offset : Fin H → Fin L, f (offset i)) =
          ∑ z : Fin L × Rest,
            f (((functionAtEquiv (L := L) i).symm z) i) := by
        exact ((functionAtEquiv (L := L) i).symm.sum_comp
          (fun offset => f (offset i))).symm
      _ = ∑ z : Fin L × Rest, f z.1 := by
        apply Finset.sum_congr rfl
        intro z _
        simp [functionAtEquiv]
      _ = ∑ r : Fin L, ∑ _g : Rest, f r := by
        rw [Fintype.sum_prod_type]
      _ = ∑ r : Fin L, (Fintype.card Rest : ℝ) * f r := by
        apply Finset.sum_congr rfl
        intro r _
        simp
      _ = (Fintype.card Rest : ℝ) * ∑ r : Fin L, f r := by
        rw [Finset.mul_sum]
  have hcard :
      Fintype.card (Fin H → Fin L) =
        L * Fintype.card Rest := by
    calc
      Fintype.card (Fin H → Fin L) =
          Fintype.card (Fin L × Rest) :=
        Fintype.card_congr (functionAtEquiv (L := L) i)
      _ = L * Fintype.card Rest := by simp
  unfold offsetAverage
  rw [hsum, hcard, Nat.cast_mul]
  field_simp [hLreal, hrest]

private theorem offsetAverage_sum {H L : ℕ} {I : Type*}
    [Fintype I] (F : I → (Fin H → Fin L) → ℝ) :
    offsetAverage (fun offset => ∑ i : I, F i offset) =
      ∑ i : I, offsetAverage (F i) := by
  classical
  unfold offsetAverage
  simp only [div_eq_mul_inv]
  rw [Finset.sum_comm, Finset.sum_mul]

private theorem offsetAverage_div {H L : ℕ}
    (F : (Fin H → Fin L) → ℝ) (c : ℝ) :
    offsetAverage (fun offset => F offset / c) =
      offsetAverage F / c := by
  classical
  unfold offsetAverage
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  ring

private theorem cast_card_filter_eq_sum_ite
    {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] :
    (((Finset.univ.filter p).card : ℕ) : ℝ) =
      ∑ i : I, if p i then (1 : ℝ) else 0 := by
  classical
  calc
    (((Finset.univ.filter p).card : ℕ) : ℝ) =
        ∑ i ∈ Finset.univ.filter p, (1 : ℝ) := by simp
    _ = ∑ i : I, if p i then (1 : ℝ) else 0 := by
      rw [Finset.sum_filter]

private def selectedOffsetEquiv (H Q L : ℕ) :
    (SelectedBlock H Q × Fin L) ≃
      (Fin H × Fin ((Q - 1) * L)) where
  toFun z :=
    (z.1.macroIdx, finProdFinEquiv (z.1.slot, z.2))
  invFun z :=
    let sr := finProdFinEquiv.symm z.2
    (⟨z.1, sr.1⟩, sr.2)
  left_inv z := by
    rcases z with ⟨⟨m, s⟩, r⟩
    simp
  right_inv z := by
    rcases z with ⟨m, k⟩
    apply Prod.ext
    · rfl
    · exact finProdFinEquiv.apply_symm_apply k

private theorem selectedOffsetEquiv_start
    (a L Q H : ℕ) (z : SelectedBlock H Q × Fin L) :
    a + z.1.macroIdx * (Q * L) + z.2 + z.1.slot * L =
      a + (selectedOffsetEquiv H Q L z).1 * (Q * L) +
        (selectedOffsetEquiv H Q L z).2 := by
  rcases z with ⟨⟨m, s⟩, r⟩
  simp [selectedOffsetEquiv, finProdFinEquiv, Nat.mul_comm,
    Nat.add_assoc]

private theorem selected_offset_sum_eq_core_sum
    {B : Type*} [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (v : Fin L → B) :
    (∑ j : SelectedBlock H Q, ∑ r : Fin L,
      if blockAt t
          (a + j.macroIdx * (Q * L) + r + j.slot * L) L = v
      then (1 : ℝ) else 0) =
      ∑ z : Fin H × Fin ((Q - 1) * L),
        if blockAt t (a + z.1 * (Q * L) + z.2) L = v
        then (1 : ℝ) else 0 := by
  classical
  let e := selectedOffsetEquiv H Q L
  let G : (Fin H × Fin ((Q - 1) * L)) → ℝ := fun z =>
    if blockAt t (a + z.1 * (Q * L) + z.2) L = v
    then 1 else 0
  calc
    (∑ j : SelectedBlock H Q, ∑ r : Fin L,
      if blockAt t
          (a + j.macroIdx * (Q * L) + r + j.slot * L) L = v
      then (1 : ℝ) else 0) =
        ∑ z : SelectedBlock H Q × Fin L,
          if blockAt t
              (a + z.1.macroIdx * (Q * L) + z.2 + z.1.slot * L) L = v
          then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ∑ z : SelectedBlock H Q × Fin L, G (e z) := by
      apply Finset.sum_congr rfl
      intro z _
      dsimp [G, e]
      rw [selectedOffsetEquiv_start]
    _ = ∑ z : Fin H × Fin ((Q - 1) * L), G z :=
      e.sum_comp G
    _ = _ := rfl

/-- Averaging the observed selected-block law over all offsets gives the law on
all starts in the complete macroblock cores. This is the averaging identity in
Kamae (1973), Theorem 3, finite painting lemmas 8–10. -/
theorem offsetAverage_selectedSecondLaw {B : Type*}
 [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ)
    (hL : 0 < L) (hH : 0 < H) (hQ : 2 ≤ Q) :
    (fun v => offsetAverage
      (fun offset => selectedSecondLaw t a L Q H offset v)) =
      macroCoreLaw t a L Q H := by
  classical
  funext v
  let J := Fintype.card (SelectedBlock H Q)
  let K := H * ((Q - 1) * L)
  let : Nonempty (SelectedBlock H Q) :=
    ⟨⟨⟨0, hH⟩, ⟨0, by omega⟩⟩⟩
  have hJNat : J ≠ 0 := by
    dsimp [J]
    exact Fintype.card_ne_zero
  have hJ : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJNat
  have hLreal : (L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hdenNat : J * L = K := by
    dsimp [J, K]
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr (selectedOffsetEquiv H Q L)
  have hden : (K : ℝ) = (J : ℝ) * (L : ℝ) := by
    exact_mod_cast hdenNat.symm
  have hselected (offset : Fin H → Fin L) :
      selectedSecondLaw t a L Q H offset v =
        (∑ j : SelectedBlock H Q,
          if blockAt t (selectedBlockStart a L Q offset j) L = v
          then (1 : ℝ) else 0) / (J : ℝ) := by
    unfold selectedSecondLaw
    rw [cast_card_filter_eq_sum_ite]
  calc
    offsetAverage
        (fun offset => selectedSecondLaw t a L Q H offset v) =
        offsetAverage (fun offset =>
          (∑ j : SelectedBlock H Q,
            if blockAt t (selectedBlockStart a L Q offset j) L = v
            then (1 : ℝ) else 0) / (J : ℝ)) := by
      apply congrArg offsetAverage
      funext offset
      exact hselected offset
    _ = (∑ j : SelectedBlock H Q,
          offsetAverage (fun offset =>
            if blockAt t (selectedBlockStart a L Q offset j) L = v
            then (1 : ℝ) else 0)) / (J : ℝ) := by
      rw [offsetAverage_div, offsetAverage_sum]
    _ = (∑ j : SelectedBlock H Q,
          (∑ r : Fin L,
            if blockAt t
                (a + j.macroIdx * (Q * L) + r + j.slot * L) L = v
            then (1 : ℝ) else 0) / (L : ℝ)) / (J : ℝ) := by
      apply congrArg (fun x : ℝ => x / (J : ℝ))
      apply Finset.sum_congr rfl
      intro j _
      simpa [selectedBlockStart, Nat.add_assoc] using
        (offsetAverage_coordinate hL j.macroIdx
          (fun r : Fin L =>
            if blockAt t
                (a + j.macroIdx * (Q * L) + r + j.slot * L) L = v
            then (1 : ℝ) else 0))
    _ = (∑ j : SelectedBlock H Q, ∑ r : Fin L,
          if blockAt t
              (a + j.macroIdx * (Q * L) + r + j.slot * L) L = v
          then (1 : ℝ) else 0) / (K : ℝ) := by
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, hden]
      field_simp [hJ, hLreal]
    _ = (∑ z : Fin H × Fin ((Q - 1) * L),
          if blockAt t (a + z.1 * (Q * L) + z.2) L = v
          then (1 : ℝ) else 0) / (K : ℝ) := by
      rw [selected_offset_sum_eq_core_sum]
    _ = macroCoreLaw t a L Q H v := by
      unfold macroCoreLaw
      rw [cast_card_filter_eq_sum_ite]

private def macroCoreStart (L Q : ℕ) {H : ℕ}
    (z : Fin H × Fin ((Q - 1) * L)) : ℕ :=
  z.1 * (Q * L) + z.2

private def macroCoreStarts (L Q H : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin H × Fin ((Q - 1) * L))).image
    (macroCoreStart L Q)

private theorem macroCoreStart_injective
    (L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q) :
    Function.Injective (macroCoreStart L Q :
      Fin H × Fin ((Q - 1) * L) → ℕ) := by
  intro z w hstart
  rcases z with ⟨zm, zr⟩
  rcases w with ⟨wm, wr⟩
  let M := Q * L
  have hM : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (by omega) hL
  have hcore_lt : (Q - 1) * L < M := by
    dsimp [M]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hL
  have hzr : (zr : ℕ) < M := lt_trans zr.isLt hcore_lt
  have hwr : (wr : ℕ) < M := lt_trans wr.isLt hcore_lt
  have hbase : (zm : ℕ) * M + zr = (wm : ℕ) * M + wr := by
    simpa [macroCoreStart, M] using hstart
  have quotient_eq (m r : ℕ) (hr : r < M) :
      (m * M + r) / M = m := by
    calc
      (m * M + r) / M = (r + M * m) / M := by
        rw [Nat.add_comm, Nat.mul_comm m M]
      _ = r / M + m := Nat.add_mul_div_left r m hM
      _ = m := by rw [Nat.div_eq_of_lt hr, Nat.zero_add]
  have hmval : (zm : ℕ) = (wm : ℕ) := by
    calc
      (zm : ℕ) = ((zm : ℕ) * M + zr) / M :=
        (quotient_eq (zm : ℕ) zr hzr).symm
      _ = ((wm : ℕ) * M + wr) / M :=
        congrArg (fun n => n / M) hbase
      _ = (wm : ℕ) := quotient_eq (wm : ℕ) wr hwr
  have hm : zm = wm := Fin.ext hmval
  subst wm
  have hrval : (zr : ℕ) = (wr : ℕ) := Nat.add_left_cancel hbase
  have hr : zr = wr := Fin.ext hrval
  subst wr
  rfl

private theorem macroCoreStarts_card
    (L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q) :
    (macroCoreStarts L Q H).card = H * ((Q - 1) * L) := by
  unfold macroCoreStarts
  rw [Finset.card_image_of_injective _
    (macroCoreStart_injective L Q H hL hQ)]
  simp

private theorem macroCoreStarts_nonempty
    (L Q H : ℕ) (hL : 0 < L) (hH : 0 < H) (hQ : 2 ≤ Q) :
    (macroCoreStarts L Q H).Nonempty := by
  have hcore : 0 < (Q - 1) * L :=
    Nat.mul_pos (by omega) hL
  let z : Fin H × Fin ((Q - 1) * L) :=
    (⟨0, hH⟩, ⟨0, hcore⟩)
  refine ⟨macroCoreStart L Q z, ?_⟩
  unfold macroCoreStarts
  exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩

private theorem macroCoreStarts_subset_range
    (T L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hfloor : H = T / (Q * L)) :
    macroCoreStarts L Q H ⊆ Finset.range T := by
  intro s hs
  unfold macroCoreStarts at hs
  rcases Finset.mem_image.mp hs with ⟨z, _hz, rfl⟩
  rw [Finset.mem_range]
  let M := Q * L
  have hM : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (by omega) hL
  have hcore_lt : (Q - 1) * L < M := by
    dsimp [M]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hL
  have hr : (z.2 : ℕ) < M := lt_trans z.2.isLt hcore_lt
  have hnext :
      (z.1 : ℕ) * M + z.2 < ((z.1 : ℕ) + 1) * M := by
    calc
      (z.1 : ℕ) * M + z.2 < (z.1 : ℕ) * M + M :=
        Nat.add_lt_add_left hr _
      _ = ((z.1 : ℕ) + 1) * M := by
        rw [Nat.add_mul, one_mul]
  have hmacro : ((z.1 : ℕ) + 1) * M ≤ H * M :=
    Nat.mul_le_mul_right M (Nat.succ_le_of_lt z.1.isLt)
  have hfloorBound : H * M ≤ T := by
    dsimp [M]
    rw [hfloor]
    exact Nat.div_mul_le_self T (Q * L)
  exact lt_of_lt_of_le hnext (hmacro.trans hfloorBound)

private theorem card_filter_range_eq_countP (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert, List.range_succ,
          ih, hp]

private theorem shifted_prefix_eq_blockAt
    {B : Type*} (t : ℕ → B) (a s L : ℕ) (v : Fin L → B) :
    prefixList (fun j => t (a + (s + j))) L = List.ofFn v ↔
      blockAt t (a + s) L = v := by
  simp only [prefixList, List.ofFn_inj]
  have hfunctions :
      (fun i : Fin L => t (a + (s + i))) =
        blockAt t (a + s) L := by
    funext i
    simp only [blockAt]
    rw [Nat.add_assoc]
  rw [hfunctions]

private theorem intervalEmpiricalLaw_eq_starts
    {B : Type*} [Finite B] [DecidableEq B]
    (t : ℕ → B) (a T L : ℕ) :
    intervalEmpiricalLaw t a T L =
      empiricalLawOnStarts (fun i => t (a + i)) (Finset.range T) L := by
  classical
  let := Fintype.ofFinite B
  funext v
  unfold intervalEmpiricalLaw intervalWordCount empiricalLawOnStarts
    wordCountOnStarts wordCount
  simp only [Finset.card_range, List.length_ofFn]
  congr 1
  have hcount := card_filter_range_eq_countP
    (fun i =>
      decide (prefixList (fun j => t (a + (i + j))) L = List.ofFn v)) T
  simp only [decide_eq_true_eq] at hcount
  exact congrArg Nat.cast hcount.symm

private theorem macroCoreLaw_eq_starts
    {B : Type*} [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q) :
    macroCoreLaw t a L Q H =
      empiricalLawOnStarts (fun i => t (a + i))
        (macroCoreStarts L Q H) L := by
  classical
  funext v
  have hcount :
      (((Finset.univ : Finset (Fin H × Fin ((Q - 1) * L))).filter
          (fun z =>
            blockAt t (a + z.1 * (Q * L) + z.2) L = v)).card =
        ((macroCoreStarts L Q H).filter fun s =>
          prefixList (fun j => t (a + (s + j))) L = List.ofFn v).card) := by
    apply Finset.card_bij
      (fun z _ => macroCoreStart L Q z)
    · intro z hz
      have hzparts := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · unfold macroCoreStarts
        exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩
      · exact (shifted_prefix_eq_blockAt t a (macroCoreStart L Q z) L v).mpr
          (by simpa [macroCoreStart, Nat.add_assoc] using hzparts.2)
    · intro z _ w _ hzw
      exact macroCoreStart_injective L Q H hL hQ hzw
    · intro s hs
      have hsparts := Finset.mem_filter.mp hs
      unfold macroCoreStarts at hsparts
      rcases Finset.mem_image.mp hsparts.1 with ⟨z, _hz, rfl⟩
      refine ⟨z, ?_, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
      exact (by
        have hblock :=
          (shifted_prefix_eq_blockAt t a (macroCoreStart L Q z) L v).mp
            hsparts.2
        simpa [macroCoreStart, Nat.add_assoc] using hblock)
  have hcountReal :
      ((((Finset.univ : Finset (Fin H × Fin ((Q - 1) * L))).filter
          (fun z =>
            blockAt t (a + z.1 * (Q * L) + z.2) L = v)).card : ℕ) : ℝ) =
        ((((macroCoreStarts L Q H).filter fun s =>
          prefixList (fun j => t (a + (s + j))) L = List.ofFn v).card : ℕ) : ℝ) :=
    congrArg (fun n : ℕ => (n : ℝ)) hcount
  unfold macroCoreLaw empiricalLawOnStarts wordCountOnStarts
  rw [macroCoreStarts_card L Q H hL hQ]
  simpa only [List.length_ofFn] using
    congrArg
      (fun x : ℝ => x / ((H * ((Q - 1) * L) : ℕ) : ℝ))
      hcountReal

private theorem deletion_fraction_bound
    (T L Q H : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hT : 0 < T) (hfloor : H = T / (Q * L)) :
    ((T - H * ((Q - 1) * L) : ℕ) : ℝ) / (T : ℝ) ≤
      (1 : ℝ) / Q + ((Q * L : ℕ) : ℝ) / T := by
  let M := Q * L
  let C := (Q - 1) * L
  have hM : 0 < M := by
    dsimp [M]
    exact Nat.mul_pos (by omega) hL
  have hMsplit : M = C + L := by
    dsimp [M, C]
    nth_rewrite 1 [show Q = (Q - 1) + 1 by omega]
    rw [Nat.add_mul, one_mul]
  have hlower : H * M ≤ T := by
    rw [hfloor]
    exact Nat.div_mul_le_self T M
  have hdecomp : T = T % M + H * M := by
    calc
      T = T % M + M * (T / M) := (Nat.mod_add_div T M).symm
      _ = T % M + H * M := by rw [← hfloor, Nat.mul_comm]
  have hmod : T % M < M := Nat.mod_lt T hM
  have hupper : T ≤ H * M + M := by omega
  have hsplit : H * M = H * C + H * L := by
    rw [hMsplit, Nat.mul_add]
  have hsmall : H * C ≤ T := by omega
  have hdeleted : T - H * C ≤ H * L + M := by omega
  have hdeletedReal :
      ((T - H * C : ℕ) : ℝ) ≤
        ((H * L : ℕ) : ℝ) + (M : ℝ) := by
    exact_mod_cast hdeleted
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hQreal : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcrossNat : Q * (H * L) ≤ T := by
    calc
      Q * (H * L) = H * M := by
        dsimp [M]
        ring
      _ ≤ T := hlower
  have hcrossReal :
      (Q : ℝ) * ((H * L : ℕ) : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast hcrossNat
  have hHLratio :
      ((H * L : ℕ) : ℝ) / (T : ℝ) ≤ (1 : ℝ) / (Q : ℝ) := by
    have hdiv :
        ((H * L : ℕ) : ℝ) ≤ (T : ℝ) / (Q : ℝ) := by
      apply (le_div_iff₀ hQreal).2
      simpa [mul_comm] using hcrossReal
    apply (div_le_iff₀ hTreal).2
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  change ((T - H * C : ℕ) : ℝ) / (T : ℝ) ≤
    (1 : ℝ) / Q + (M : ℝ) / T
  calc
    ((T - H * C : ℕ) : ℝ) / (T : ℝ) ≤
        (((H * L : ℕ) : ℝ) + (M : ℝ)) / (T : ℝ) :=
      (div_le_div_iff_of_pos_right hTreal).2 hdeletedReal
    _ = ((H * L : ℕ) : ℝ) / (T : ℝ) + (M : ℝ) / (T : ℝ) := by
      rw [add_div]
    _ ≤ (1 : ℝ) / (Q : ℝ) + (M : ℝ) / (T : ℝ) :=
      add_le_add_left hHLratio _

/-- The macro-core empirical law differs from the full interval empirical law
by at most twice the deleted relative mass. This is the deletion estimate in
Kamae (1973), Theorem 3, finite painting lemmas 8–10. -/
theorem macroCoreLaw_lOne_le_interval {B : Type*}
    [Fintype B] [DecidableEq B]
    (t : ℕ → B) (a L Q H T : ℕ)
    (hL : 0 < L) (hQ : 2 ≤ Q) (hH : 0 < H) (hT : 0 < T)
    (hfloor : H = T / (Q * L)) :
    finiteLOne (macroCoreLaw t a L Q H)
        (intervalEmpiricalLaw t a T L) ≤
      2 * (1 / (Q : ℝ) + ((Q * L : ℕ) : ℝ) / (T : ℝ)) := by
  let shifted : ℕ → B := fun i => t (a + i)
  let small := macroCoreStarts L Q H
  let large := Finset.range T
  have hsmall : small.Nonempty := by
    dsimp [small]
    exact macroCoreStarts_nonempty L Q H hL hH hQ
  have hlarge : large.Nonempty := by
    refine ⟨0, ?_⟩
    dsimp [large]
    exact Finset.mem_range.mpr hT
  have hsub : small ⊆ large := by
    dsimp [small, large]
    exact macroCoreStarts_subset_range T L Q H hL hQ hfloor
  have hraw :=
    empiricalLawOnStarts_lOne_le shifted hsub hsmall hlarge L
  have hmacro := macroCoreLaw_eq_starts t a L Q H hL hQ
  have hinterval := intervalEmpiricalLaw_eq_starts t a T L
  dsimp [shifted, small, large] at hraw
  rw [← hmacro, ← hinterval,
    macroCoreStarts_card L Q H hL hQ, Finset.card_range] at hraw
  have hfraction := deletion_fraction_bound T L Q H hL hQ hT hfloor
  calc
    finiteLOne (macroCoreLaw t a L Q H)
        (intervalEmpiricalLaw t a T L) ≤
        2 * (((T - H * ((Q - 1) * L) : ℕ) : ℝ) /
          (T : ℝ)) := hraw
    _ ≤ 2 * (1 / (Q : ℝ) + ((Q * L : ℕ) : ℝ) / (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hfraction (by norm_num)

end

end Agafonov.Kamae1973
