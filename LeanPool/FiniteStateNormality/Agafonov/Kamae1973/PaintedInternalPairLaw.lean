/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.StagePaint
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.StationaryInternalWindows

/-!
# Internal pair laws of painted blocks

Kamae (1973), Theorem 3, finite painting lemma 15.
-/

@[expose] public section



namespace Agafonov.Kamae1973
open scoped BigOperators
noncomputable section

/-- Extract a length-`r` window at an internal offset of a finite word. -/
def internalWord {C : Type*} {L r : ℕ}
    (u : Fin L → C) (j : Fin (L + 1 - r)) (hrL : r ≤ L) : Fin r → C :=
  fun i => u ⟨j.val + i.val, by omega⟩

private theorem segment_eq_internalWord {C : Type*} {L r : ℕ}
    (u : Fin L → C) (j : Fin (L + 1 - r)) (hrL : r ≤ L) :
    ((List.ofFn u).drop j.val).take r = List.ofFn (internalWord u j hrL) := by
  apply List.ext_get
  · simp [List.length_take, List.length_drop]
    omega
  · intro n hnLeft hnRight
    simp [internalWord]

/-- Pair the supplied labels with the actual selector symbols on a selected block. -/
def assignedPairBlock {A B : Type*}
    (t : ℕ → B) (a L Q H : ℕ) (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A)
    (j : SelectedBlock H Q) : Fin L → A × B :=
  fun i =>
    (label j i, blockAt t (selectedBlockStart a L Q offset j) L i)

/-- The empirical pair law over windows wholly inside selected blocks.
Kamae (1973), Theorem 3, finite painting lemma 15. -/
noncomputable def selectedInternalLaw {A B : Type*}
 [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    (Fin r → A × B) → ℝ :=
  fun w =>
    ((((Finset.univ : Finset
        (SelectedBlock H Q × Fin (L + 1 - r))).filter fun z =>
      internalWord
          (assignedPairBlock t a L Q H offset label z.1) z.2 hrL = w).card : ℕ) : ℝ) /
      (Fintype.card (SelectedBlock H Q × Fin (L + 1 - r)) : ℝ)

/-- Each macroblock has one fewer selected slot than its total slot count.
Kamae (1973), Theorem 3, finite painting lemma 15. -/
theorem selectedBlock_card (H Q : ℕ) :
    Fintype.card (SelectedBlock H Q) = H * (Q - 1) := by
  let e : SelectedBlock H Q ≃ Fin H × Fin (Q - 1) :=
    { toFun := fun j => (j.macroIdx, j.slot)
      invFun := fun z => ⟨z.1, z.2⟩
      left_inv := by
        intro j
        cases j
        rfl
      right_inv := by
        intro z
        cases z
        rfl }
  calc
    Fintype.card (SelectedBlock H Q) =
        Fintype.card (Fin H × Fin (Q - 1)) := Fintype.card_congr e
    _ = H * (Q - 1) := by simp

/-- Count the internal starts across all selected blocks.
Kamae (1973), Theorem 3, finite painting lemma 15. -/
theorem selectedInternalDomain_card
    (H Q L r : ℕ) :
    Fintype.card (SelectedBlock H Q × Fin (L + 1 - r)) =
      H * (Q - 1) * (L + 1 - r) := by
  simp [selectedBlock_card]

private theorem selectedInternalDomain_nonempty
    (H Q L r : ℕ) (hH : 0 < H) (hQ : 2 ≤ Q)
    (_hr : 1 ≤ r) (hrL : r ≤ L) :
    Nonempty (SelectedBlock H Q × Fin (L + 1 - r)) := by
  have hslot : 0 < Q - 1 := by omega
  have hwindow : 0 < L + 1 - r := by omega
  exact ⟨(⟨⟨0, hH⟩, ⟨0, hslot⟩⟩, ⟨0, hwindow⟩)⟩

private def selectedInternalCell {H Q L r : ℕ}
    (hr : 1 ≤ r) (hrL : r ≤ L)
    (z : SelectedBlock H Q × Fin (L + 1 - r)) :
    SelectedCell H Q L :=
  ⟨z.1.macroIdx, z.1.slot, ⟨z.2.val, by omega⟩⟩

private theorem selectedInternalCell_injective {H Q L r : ℕ}
    (hr : 1 ≤ r) (hrL : r ≤ L) :
    Function.Injective (selectedInternalCell (H := H) (Q := Q) hr hrL) := by
  rintro ⟨⟨zm, zs⟩, zj⟩ ⟨⟨wm, ws⟩, wj⟩ h
  have hm : zm = wm := congrArg (fun c => c.«macro») h
  have hs : zs = ws := congrArg (fun c => c.slot) h
  have hjval : (zj : ℕ) = (wj : ℕ) :=
    congrArg (fun c => (c.cell : ℕ)) h
  have hj : zj = wj := Fin.ext hjval
  cases hm
  cases hs
  cases hj
  rfl

private def selectedInternalOffset
    (M L r : ℕ) {H Q : ℕ} (hr : 1 ≤ r) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (z : SelectedBlock H Q × Fin (L + 1 - r)) : ℕ :=
  selectedCellOffset (Q := Q) M L offset (selectedInternalCell hr hrL z)

private theorem selectedInternalOffset_injective
    (M L Q H r : ℕ) (hL : 0 < L) (hQ : 2 ≤ Q)
    (hM : M = Q * L) (hr : 1 ≤ r) (hrL : r ≤ L)
    (offset : Fin H → Fin L) :
    Function.Injective
      (selectedInternalOffset M L r (Q := Q) hr hrL offset) :=
  (selectedCellOffset_injective M L Q H hL hQ hM offset).comp
    (selectedInternalCell_injective hr hrL)

private theorem extends_selectedCell {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (z : SelectedCell data.macroblocks
      param.blocksPerMacro param.blockLength) :
    x (a + selectedCellOffset (Q := param.blocksPerMacro)
        param.macroLength param.blockLength data.offsets z) =
      data.labels z.toBlock z.cell := by
  have hstage :=
    hx ⟨selectedCellOffset (Q := param.blocksPerMacro)
        param.macroLength param.blockLength data.offsets z,
      selectedCellOffset_lt_stage data z⟩
  exact hstage.trans (data.stageWord_selected filler z)

private theorem selectedInternalWindow_eq {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength)
    (z : SelectedBlock data.macroblocks param.blocksPerMacro ×
      Fin (param.blockLength + 1 - r)) :
    blockAt (fun n => (x n, t n))
        (a + selectedInternalOffset param.macroLength
          param.blockLength r (Q := param.blocksPerMacro)
          hr hrL data.offsets z) r =
      internalWord
        (assignedPairBlock t a param.blockLength param.blocksPerMacro
          data.macroblocks data.offsets data.labels z.1) z.2 hrL := by
  funext i
  let c : Fin param.blockLength :=
    ⟨z.2.val + i.val, by omega⟩
  let cell : SelectedCell data.macroblocks
      param.blocksPerMacro param.blockLength :=
    ⟨z.1.macroIdx, z.1.slot, c⟩
  have hfirst := extends_selectedCell data filler x hx cell
  have hoffset :
      a + selectedInternalOffset param.macroLength param.blockLength
          r (Q := param.blocksPerMacro) hr hrL data.offsets z + i.val =
        a + selectedCellOffset (Q := param.blocksPerMacro)
          param.macroLength param.blockLength data.offsets cell := by
    unfold selectedInternalOffset selectedInternalCell selectedCellOffset
    dsimp [cell, c]
    omega
  have hblock :
      a + selectedInternalOffset param.macroLength param.blockLength
          r (Q := param.blocksPerMacro) hr hrL data.offsets z + i.val =
        selectedBlockStart a param.blockLength param.blocksPerMacro
          data.offsets z.1 + c.val := by
    unfold selectedInternalOffset selectedInternalCell selectedCellOffset
      selectedBlockStart
    rw [param.macro_eq]
    dsimp [c]
    omega
  apply Prod.ext
  · change x (a + selectedInternalOffset param.macroLength
        param.blockLength r (Q := param.blocksPerMacro)
        hr hrL data.offsets z + i.val) =
      data.labels z.1 c
    rw [hoffset]
    simpa [cell, SelectedCell.toBlock] using hfirst
  · change t (a + selectedInternalOffset param.macroLength
        param.blockLength r (Q := param.blocksPerMacro)
        hr hrL data.offsets z + i.val) =
      blockAt t
        (selectedBlockStart a param.blockLength param.blocksPerMacro
          data.offsets z.1) param.blockLength c
    rw [hblock]
    rfl

private theorem card_filter_range_eq_countP
    (p : ℕ → Bool) (N : ℕ) :
    ((Finset.range N).filter fun i => p i = true).card =
      (List.range N).countP p := by
  induction N with
  | zero => simp
  | succ N ih =>
      cases hp : p N <;>
        simp [Finset.range_add_one, Finset.filter_insert, List.range_succ,
          ih, hp]

private theorem shifted_prefix_eq_blockAt
    {C : Type*} (y : ℕ → C) (a s r : ℕ) (w : Fin r → C) :
    prefixList (fun j => y (a + (s + j))) r = List.ofFn w ↔
      blockAt y (a + s) r = w := by
  simp only [prefixList, List.ofFn_inj]
  have hfunctions :
      (fun i : Fin r => y (a + (s + i))) = blockAt y (a + s) r := by
    funext i
    simp only [blockAt]
    rw [Nat.add_assoc]
  rw [hfunctions]

private theorem intervalWordCount_eq_filter_card
    {C : Type*} [DecidableEq C]
    (y : ℕ → C) (a T r : ℕ) (w : Fin r → C) :
    intervalWordCount y a T (List.ofFn w) =
      ((Finset.range T).filter fun s =>
        blockAt y (a + s) r = w).card := by
  unfold intervalWordCount wordCount
  simp only [List.length_ofFn]
  have hcount := card_filter_range_eq_countP
    (fun i =>
      decide (prefixList (fun j => y (a + (i + j))) r = List.ofFn w)) T
  simp only [decide_eq_true_eq] at hcount
  calc
    (List.range T).countP (fun i =>
        decide (prefixList (fun j => y (a + (i + j))) r = List.ofFn w)) =
      ((Finset.range T).filter fun i =>
        prefixList (fun j => y (a + (i + j))) r = List.ofFn w).card :=
      hcount.symm
    _ = ((Finset.range T).filter fun s =>
        blockAt y (a + s) r = w).card := by
      apply congrArg Finset.card
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hs, hw⟩
        exact ⟨hs, (shifted_prefix_eq_blockAt y a s r w).mp hw⟩
      · rintro ⟨hs, hw⟩
        exact ⟨hs, (shifted_prefix_eq_blockAt y a s r w).mpr hw⟩

private theorem selectedInternalCount_le_interval {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength)
    (w : Fin r → Fin b × Bool) :
    ((Finset.univ : Finset
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r))).filter fun z =>
      internalWord
        (assignedPairBlock t a param.blockLength param.blocksPerMacro
          data.macroblocks data.offsets data.labels z.1) z.2 hrL = w).card ≤
      intervalWordCount (fun n => (x n, t n)) a T (List.ofFn w) := by
  classical
  let source :=
    (Finset.univ : Finset
      (SelectedBlock data.macroblocks param.blocksPerMacro ×
        Fin (param.blockLength + 1 - r))).filter fun z =>
      internalWord
        (assignedPairBlock t a param.blockLength param.blocksPerMacro
          data.macroblocks data.offsets data.labels z.1) z.2 hrL = w
  let f :
      SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r) → ℕ :=
    selectedInternalOffset param.macroLength param.blockLength r
      (Q := param.blocksPerMacro) hr hrL data.offsets
  let target := (Finset.range T).filter fun s =>
    blockAt (fun n => (x n, t n)) (a + s) r = w
  have hinj : Function.Injective f := by
    dsimp [f]
    exact selectedInternalOffset_injective
      param.macroLength param.blockLength param.blocksPerMacro
      data.macroblocks r
      (lt_of_lt_of_le Nat.zero_lt_one param.one_le_blockLength)
      param.two_le_blocksPerMacro param.macro_eq hr hrL data.offsets
  have hsubset : source.image f ⊆ target := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨z, hz, rfl⟩
    have hzparts := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · exact Finset.mem_range.mpr (by
        simpa [f, selectedInternalOffset] using
          selectedCellOffset_lt_stage data (selectedInternalCell hr hrL z))
    · calc
        blockAt (fun n => (x n, t n)) (a + f z) r =
            internalWord
              (assignedPairBlock t a param.blockLength param.blocksPerMacro
                data.macroblocks data.offsets data.labels z.1) z.2 hrL := by
          simpa [f] using
            (selectedInternalWindow_eq data filler x hx r hr hrL z)
        _ = w := hzparts.2
  have hcard : source.card = (source.image f).card := by
    rw [Finset.card_image_of_injective _ hinj]
  rw [intervalWordCount_eq_filter_card]
  change source.card ≤ target.card
  calc
    source.card = (source.image f).card := hcard
    _ ≤ target.card := Finset.card_le_card hsubset

/-- The internal starts contribute no more mass than all interval starts.
Kamae (1973), Theorem 3, finite painting lemma 15. -/
theorem selectedInternalLaw_scaled_le_interval {b : ℕ}
    {P : LetterDistribution b} {t : ℕ → Bool}
    {μ : BlockFamily Bool} {ν : BlockFamily (Fin b × Bool)}
    {a T R : ℕ} {β : ℝ} {param : PaintingParameters P R β}
    (data : StageAssignmentData P t μ ν a T R β param)
    (hT : 0 < T) (hH : 0 < data.macroblocks)
    (filler : Fin b) (x : ℕ → Fin b)
    (hx : ExtendsInterval a (data.stageWord filler) x)
    (r : ℕ) (hr : 1 ≤ r) (hrL : r ≤ param.blockLength)
    (w : Fin r → Fin b × Bool) :
    (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) *
      selectedInternalLaw t a param.blockLength param.blocksPerMacro
        data.macroblocks r hrL data.offsets data.labels w ≤
      intervalEmpiricalLaw (fun n => (x n, t n)) a T r w := by
  let : Nonempty
      (SelectedBlock data.macroblocks param.blocksPerMacro ×
        Fin (param.blockLength + 1 - r)) :=
    selectedInternalDomain_nonempty data.macroblocks
      param.blocksPerMacro param.blockLength r hH
      param.two_le_blocksPerMacro hr hrL
  have hcard :
      (Fintype.card
        (SelectedBlock data.macroblocks param.blocksPerMacro ×
          Fin (param.blockLength + 1 - r)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hTreal : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hcount :=
    selectedInternalCount_le_interval data filler x hx r hr hrL w
  unfold selectedInternalLaw intervalEmpiricalLaw
  have hcancel :
      (Fintype.card
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r)) : ℝ) / (T : ℝ) *
        (((((Finset.univ : Finset
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r))).filter fun z =>
          internalWord
            (assignedPairBlock t a param.blockLength param.blocksPerMacro
              data.macroblocks data.offsets data.labels z.1) z.2 hrL = w).card : ℕ) : ℝ) /
          (Fintype.card
            (SelectedBlock data.macroblocks param.blocksPerMacro ×
              Fin (param.blockLength + 1 - r)) : ℝ)) =
        (((((Finset.univ : Finset
          (SelectedBlock data.macroblocks param.blocksPerMacro ×
            Fin (param.blockLength + 1 - r))).filter fun z =>
          internalWord
            (assignedPairBlock t a param.blockLength param.blocksPerMacro
              data.macroblocks data.offsets data.labels z.1) z.2 hrL = w).card : ℕ) : ℝ) /
          (T : ℝ)) := by
    field_simp [hcard, ne_of_gt hTreal]
  rw [hcancel]
  exact (div_le_div_iff_of_pos_right hTreal).2 (Nat.cast_le.mpr hcount)

private theorem sum_card_fibers
    {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
    (f : I → D) :
    ∑ d : D, ((Finset.univ : Finset I).filter fun i => f i = d).card =
      Fintype.card I := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- The empirical internal-window law is normalized.
Kamae (1973), Theorem 3, finite painting lemma 15. -/
theorem selectedInternalLaw_sum_eq_one {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ)
    (hH : 0 < H) (hQ : 2 ≤ Q) (hr : 1 ≤ r) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A) :
    ∑ w, selectedInternalLaw t a L Q H r hrL offset label w = 1 := by
  classical
  let : Nonempty (SelectedBlock H Q × Fin (L + 1 - r)) :=
    selectedInternalDomain_nonempty H Q L r hH hQ hr hrL
  have hcountNat :=
    sum_card_fibers (fun z : SelectedBlock H Q × Fin (L + 1 - r) =>
      internalWord (assignedPairBlock t a L Q H offset label z.1)
        z.2 hrL)
  have hcountReal :
      (∑ w : Fin r → A × B,
        ((((Finset.univ : Finset
          (SelectedBlock H Q × Fin (L + 1 - r))).filter fun z =>
          internalWord (assignedPairBlock t a L Q H offset label z.1)
            z.2 hrL = w).card : ℕ) : ℝ)) =
        (Fintype.card (SelectedBlock H Q × Fin (L + 1 - r)) : ℝ) := by
    rw [← Nat.cast_sum, hcountNat]
  have hcard :
      (Fintype.card (SelectedBlock H Q × Fin (L + 1 - r)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold selectedInternalLaw
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, hcountReal, mul_inv_cancel₀ hcard]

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

private theorem sum_cast_fiber_card_on_event
    {I U : Type*} [Fintype I] [Fintype U] [DecidableEq U]
    (f : I → U) (E : U → Prop) [DecidablePred E] :
    (∑ u : U, if E u then
      ((((Finset.univ : Finset I).filter fun i => f i = u).card : ℕ) : ℝ)
      else 0) =
      ((((Finset.univ : Finset I).filter fun i => E (f i)).card : ℕ) : ℝ) := by
  classical
  calc
    (∑ u : U, if E u then
        ((((Finset.univ : Finset I).filter fun i => f i = u).card : ℕ) : ℝ)
        else 0) =
      ∑ u : U, ∑ i : I,
        if E u ∧ f i = u then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [cast_card_filter_eq_sum_ite]
      by_cases hu : E u
      · rw [ite_eq_left hu]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : f i = u <;> simp [hu, hi]
      · rw [ite_eq_right hu]
        symm
        apply Finset.sum_eq_zero
        intro i _
        simp [hu]
    _ = ∑ i : I, ∑ u : U,
        if E u ∧ f i = u then (1 : ℝ) else 0 := Finset.sum_comm
    _ = ∑ i : I, if E (f i) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : E (f i)
      · rw [ite_eq_left hi]
        calc
          (∑ u : U, if E u ∧ f i = u then (1 : ℝ) else 0) =
              ∑ u : U, if u = f i then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hfu : f i = u
            · subst u
              simp [hi]
            · have huf : u ≠ f i := by
                intro h
                exact hfu h.symm
              simp [hfu, huf]
          _ = 1 := by simp
      · rw [ite_eq_right hi]
        apply Finset.sum_eq_zero
        intro u _
        by_cases hfu : f i = u
        · subst u
          simp [hi]
        · simp [hfu]
    _ = ((((Finset.univ : Finset I).filter fun i => E (f i)).card : ℕ) : ℝ) :=
      (cast_card_filter_eq_sum_ite (fun i => E (f i))).symm

private theorem selectedPairLaw_eq_fiberRatio {A B : Type*}
 [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H : ℕ) (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A)
    (u : Fin L → A × B) :
    selectedPairLaw t a L Q H offset label u =
      (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
        assignedPairBlock t a L Q H offset label j = u).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) := by
  classical
  unfold selectedPairLaw reindexLaw selectedCoordinateLaw
  have hfilter :
      ((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
        label j = ((wordPairEquiv L).symm u).1 ∧
          blockAt t (selectedBlockStart a L Q offset j) L =
            ((wordPairEquiv L).symm u).2) =
      ((Finset.univ : Finset (SelectedBlock H Q)).filter fun j =>
        assignedPairBlock t a L Q H offset label j = u) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change
      (label j = (fun i => (u i).1) ∧
        blockAt t (selectedBlockStart a L Q offset j) L =
          (fun i => (u i).2)) ↔
        assignedPairBlock t a L Q H offset label j = u
    constructor
    · rintro ⟨hlabel, hblock⟩
      funext i
      change
        (label j i,
          blockAt t (selectedBlockStart a L Q offset j) L i) = u i
      rw [hlabel, hblock]
    · intro hpair
      constructor
      · funext i
        have hi := congrFun hpair i
        change
          (label j i,
            blockAt t (selectedBlockStart a L Q offset j) L i) = u i at hi
        simpa using congrArg Prod.fst hi
      · funext i
        have hi := congrFun hpair i
        change
          (label j i,
            blockAt t (selectedBlockStart a L Q offset j) L i) = u i at hi
        simpa using congrArg Prod.snd hi
  rw [hfilter]

private theorem selectedPairLaw_internal_sum {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A)
    (j : Fin (L + 1 - r)) (w : Fin r → A × B) :
    (∑ u : Fin L → A × B,
      if internalWord u j hrL = w then
        selectedPairLaw t a L Q H offset label u else 0) =
      (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
        internalWord
          (assignedPairBlock t a L Q H offset label k) j hrL = w).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) := by
  classical
  calc
    (∑ u : Fin L → A × B,
      if internalWord u j hrL = w then
        selectedPairLaw t a L Q H offset label u else 0) =
      ∑ u : Fin L → A × B,
        if internalWord u j hrL = w then
          (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
            assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ) /
            (Fintype.card (SelectedBlock H Q) : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [selectedPairLaw_eq_fiberRatio]
    _ = (∑ u : Fin L → A × B,
        if internalWord u j hrL = w then
          ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
            assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ)
        else 0) / (Fintype.card (SelectedBlock H Q) : ℝ) := by
      simp only [div_eq_mul_inv]
      calc
        (∑ u : Fin L → A × B,
          if internalWord u j hrL = w then
            ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
              assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ) *
              (Fintype.card (SelectedBlock H Q) : ℝ)⁻¹
          else 0) =
            ∑ u : Fin L → A × B,
              (if internalWord u j hrL = w then
                ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
                  assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ)
              else 0) * (Fintype.card (SelectedBlock H Q) : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hu : internalWord u j hrL = w <;> simp [hu]
        _ = (∑ u : Fin L → A × B,
              if internalWord u j hrL = w then
                ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
                  assignedPairBlock t a L Q H offset label k = u).card : ℕ) : ℝ)
              else 0) * (Fintype.card (SelectedBlock H Q) : ℝ)⁻¹ := by
          rw [← Finset.sum_mul]
    _ = (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
        internalWord
          (assignedPairBlock t a L Q H offset label k) j hrL = w).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) := by
      rw [sum_cast_fiber_card_on_event]

private theorem sum_internal_filter_card {I K : Type*}
    [Fintype I] [Fintype K]
    (E : I → K → Prop) [∀ i k, Decidable (E i k)] :
    (∑ k : K,
      ((((Finset.univ : Finset I).filter fun i => E i k).card : ℕ) : ℝ)) =
      ((((Finset.univ : Finset (I × K)).filter fun z =>
        E z.1 z.2).card : ℕ) : ℝ) := by
  classical
  calc
    (∑ k : K,
      ((((Finset.univ : Finset I).filter fun i => E i k).card : ℕ) : ℝ)) =
      ∑ k : K, ∑ i : I, if E i k then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      rw [cast_card_filter_eq_sum_ite]
    _ = ∑ i : I, ∑ k : K, if E i k then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ = ∑ z : I × K, if E z.1 z.2 then (1 : ℝ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = ((((Finset.univ : Finset (I × K)).filter fun z =>
        E z.1 z.2).card : ℕ) : ℝ) :=
      (cast_card_filter_eq_sum_ite (fun z : I × K => E z.1 z.2)).symm

/-- The internal-window marginal counts selected windows with their block weights.
Kamae (1973), Theorem 3, finite painting lemma 15. -/
theorem internalWindowLaw_selectedPair_eq {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : ℕ → B) (a L Q H r : ℕ) (hrL : r ≤ L)
    (offset : Fin H → Fin L)
    (label : SelectedBlock H Q → Fin L → A)
    (w : Fin r → A × B) :
    internalWindowLaw L r
        (selectedPairLaw t a L Q H offset label) w =
      (((((Finset.univ : Finset
          (SelectedBlock H Q × Fin (L + 1 - r))).filter fun z =>
        internalWord
          (assignedPairBlock t a L Q H offset label z.1) z.2 hrL = w).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) /
        (L : ℝ) := by
  classical
  unfold internalWindowLaw
  calc
    (∑ j : Fin (L + 1 - r), ∑ u : Fin L → A × B,
        if ((List.ofFn u).drop (j : ℕ)).take r = List.ofFn w then
          selectedPairLaw t a L Q H offset label u else 0) / (L : ℝ) =
      (∑ j : Fin (L + 1 - r), ∑ u : Fin L → A × B,
        if internalWord u j hrL = w then
          selectedPairLaw t a L Q H offset label u else 0) / (L : ℝ) := by
      apply congrArg (fun q : ℝ => q / (L : ℝ))
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro u _
      have hiff :
          (((List.ofFn u).drop j.val).take r = List.ofFn w) ↔
            internalWord u j hrL = w := by
        rw [segment_eq_internalWord u j hrL]
        simp only [List.ofFn_inj]
      by_cases hsegment : ((List.ofFn u).drop j.val).take r = List.ofFn w
      · have hinternal : internalWord u j hrL = w := hiff.mp hsegment
        rw [ite_eq_left hsegment, ite_eq_left hinternal]
      · have hinternal : internalWord u j hrL ≠ w := by
          intro h
          exact hsegment (hiff.mpr h)
        rw [ite_eq_right hsegment, ite_eq_right hinternal]
    _ = (∑ j : Fin (L + 1 - r),
        (((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
          internalWord
            (assignedPairBlock t a L Q H offset label k) j hrL = w).card : ℕ) : ℝ) /
          (Fintype.card (SelectedBlock H Q) : ℝ))) / (L : ℝ) := by
      apply congrArg (fun q : ℝ => q / (L : ℝ))
      apply Finset.sum_congr rfl
      intro j _
      exact selectedPairLaw_internal_sum t a L Q H r hrL
        offset label j w
    _ = ((∑ j : Fin (L + 1 - r),
        ((((Finset.univ : Finset (SelectedBlock H Q)).filter fun k =>
          internalWord
            (assignedPairBlock t a L Q H offset label k) j hrL = w).card : ℕ) : ℝ)) /
          (Fintype.card (SelectedBlock H Q) : ℝ)) / (L : ℝ) := by
      apply congrArg (fun q : ℝ => q / (L : ℝ))
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    _ = (((((Finset.univ : Finset
          (SelectedBlock H Q × Fin (L + 1 - r))).filter fun z =>
        internalWord
          (assignedPairBlock t a L Q H offset label z.1) z.2 hrL = w).card : ℕ) : ℝ) /
        (Fintype.card (SelectedBlock H Q) : ℝ)) / (L : ℝ) := by
      rw [sum_internal_filter_card]

end

end Agafonov.Kamae1973
