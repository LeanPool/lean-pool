/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformInputTuple

/-!
# Semantic contract of the one-pass tuple parser

Holzer (2002), Lemma 7 and Theorem 8. The parser terminates on every
input, and its Boolean result and register contents are determined by the
pure list parser `tupleParse`.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

local notation "V" => headRegValue
local notation "H" => headRegHeads

/-- Number of leading ones. -/
def leadTrues : List Bool → ℕ
  | true :: t => leadTrues t + 1
  | false :: _ => 0
  | [] => 0

/-- The remainder after a terminated unary field, if the terminator exists. -/
def afterField : List Bool → Option (List Bool)
  | true :: t => afterField t
  | false :: t => some t
  | [] => none

/-- The symbol read at the head of a suffix. -/
def symOf : List Bool → InputSymbol
  | [] => .rightEnd
  | b :: _ => .bit b

/-- The pure list parser for a fixed number of unary fields. -/
def tupleParse : ℕ → List Bool → Option (List ℕ)
  | 0, t => if t = [] then some [] else none
  | r+1, t =>
      match afterField t with
      | none => none
      | some u => (tupleParse r u).map (leadTrues t :: ·)

theorem leadTrues_le_length : ∀ t : List Bool, leadTrues t ≤ t.length
  | [] => le_refl _
  | true :: t => by
      have := leadTrues_le_length t
      simp [leadTrues]; omega
  | false :: t => by simp [leadTrues]

theorem leadTrues_drop :
    ∀ (t : List Bool) (e : ℕ), e ≤ leadTrues t →
      leadTrues (t.drop e) = leadTrues t - e
  | [], e, h => by simp [leadTrues]
  | true :: t, 0, _ => by simp
  | true :: t, e+1, h => by
      have h' : e ≤ leadTrues t := by simp [leadTrues] at h; omega
      have := leadTrues_drop t e h'
      rw [List.drop_succ_cons, this]
      simp only [leadTrues]
      omega
  | false :: t, e, h => by
      change e ≤ 0 at h
      have he := Nat.eq_zero_of_le_zero h
      subst e
      simp [leadTrues]

theorem lead_drop_cases : ∀ t : List Bool,
    (t.drop (leadTrues t) = [] ∧ afterField t = none) ∨
      ∃ u, t.drop (leadTrues t) = false :: u ∧ afterField t = some u
  | [] => Or.inl ⟨rfl, rfl⟩
  | true :: t => by
      rcases lead_drop_cases t with ⟨h1, h2⟩ | ⟨u, h1, h2⟩
      · left
        exact ⟨by simpa [leadTrues] using h1, by simpa [afterField] using h2⟩
      · right
        exact ⟨u, by simpa [leadTrues] using h1, by simpa [afterField] using h2⟩
  | false :: t => Or.inr ⟨t, by simp [leadTrues], by simp [afterField]⟩

theorem afterField_drop :
    ∀ (t u : List Bool), afterField t = some u → u = t.drop (leadTrues t + 1)
  | [], u, h => by simp [afterField] at h
  | true :: t, u, h => by
      simp only [afterField] at h
      have := afterField_drop t u h
      simpa [leadTrues] using this
  | false :: t, u, h => by
      simp [afterField] at h
      simp [leadTrues, h]

theorem afterField_eq :
    ∀ (t u : List Bool), afterField t = some u →
      t = holzerUnaryCode (leadTrues t) ++ u
  | [], u, h => by simp [afterField] at h
  | true :: t, u, h => by
      simp only [afterField] at h
      have := afterField_eq t u h
      simp only [leadTrues, holzerUnaryCode, List.cons_append]
      exact congrArg (List.cons true) this
  | false :: t, u, h => by
      change some t = some u at h
      cases h
      simp [leadTrues, holzerUnaryCode]

theorem unary_parse (c : ℕ) (u : List Bool) :
    afterField (holzerUnaryCode c ++ u) = some u ∧
      leadTrues (holzerUnaryCode c ++ u) = c := by
  induction c with
  | zero => simp [holzerUnaryCode, afterField, leadTrues]
  | succ c ih => simp [holzerUnaryCode, afterField, leadTrues, ih]

theorem tupleParse_code :
    ∀ l : List ℕ, tupleParse l.length (holzerTupleCode l) = some l
  | [] => by simp [tupleParse, holzerTupleCode]
  | a :: l => by
      have h := unary_parse a (holzerTupleCode l)
      simp only [List.length_cons, holzerTupleCode, tupleParse, h.1, h.2,
        tupleParse_code l]
      rfl

theorem tupleParse_sound :
    ∀ (r : ℕ) (t : List Bool) (l : List ℕ), tupleParse r t = some l →
      t = holzerTupleCode l ∧ l.length = r
  | 0, t, l, h => by
      by_cases ht : t = []
      · subst t
        change some [] = some l at h
        cases h
        exact ⟨rfl, rfl⟩
      · simp [tupleParse, ht] at h
  | r+1, t, l, h => by
      cases hu : afterField t with
      | none => simp [tupleParse, hu] at h
      | some u =>
          simp only [tupleParse, hu] at h
          obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨h1, h2⟩ := tupleParse_sound r u l' hl'
          refine ⟨?_, by simp [h2]⟩
          have := afterField_eq t u hu
          rw [holzerTupleCode, ← h1]
          exact this

theorem symOf_true_lead {t : List Bool} (h : symOf t = .bit true) :
    0 < leadTrues t := by
  cases t with
  | nil => simp [symOf] at h
  | cons b s =>
      cases b with
      | true => simp [leadTrues]
      | false => simp [symOf] at h

theorem lead_of_not_true {t : List Bool} (h : symOf t ≠ .bit true) :
    leadTrues t = 0 := by
  cases t with
  | nil => rfl
  | cons b s =>
      cases b with
      | true => exact absurd (by simp [symOf]) h
      | false => rfl

/-- The marked input symbol at an interior or right-marker position is the
head of the corresponding suffix. -/
theorem read_symOf (w : List Bool) (a : Fin (w.length + 2)) (ha : 1 ≤ a.val) :
    headMarkInput (HolzerRead w a) = symOf (w.drop (a.val-1)) := by
  by_cases hr : a.val = w.length+1
  · have h1 : HolzerRead w a = .right := (bp_read_right w a).mpr hr
    rw [h1, List.drop_of_length_le (by omega)]
    rfl
  · have hl : a.val ≠ 0 := by omega
    have hlt : a.val - 1 < w.length := by
      have := a.isLt
      omega
    have h1 : HolzerRead w a = .letter (w[a.val-1]'hlt) := by
      simp [HolzerRead, hl, hr]
    rw [h1, List.drop_eq_getElem_cons hlt]
    rfl

theorem read_bit_le (w : List Bool) (a : Fin (w.length + 2)) (b : Bool)
    (h : headMarkInput (HolzerRead w a) = .bit b) : a.val ≤ w.length := by
  by_contra hc
  have hr : a.val = w.length+1 := by
    have := a.isLt
    omega
  have h1 : HolzerRead w a = .right := (bp_read_right w a).mpr hr
  rw [h1] at h
  simp [headMarkInput] at h

theorem read_step {k : ℕ} (w : List Bool) (p u : HeadPos k w.length) (i : Fin k)
    (hj : 1 ≤ (p i).val) (hu : (p i).val ≤ (u i).val) :
    headMarkInput (HolzerRead w (u i)) =
      symOf ((w.drop ((p i).val-1)).drop ((u i).val-(p i).val)) := by
  rw [read_symOf w (u i) (by omega), List.drop_drop]
  have : (p i).val - 1 + ((u i).val - (p i).val) = (u i).val - 1 := by omega
  rw [this]

theorem headFrame_trans {k n : ℕ} {A B C : Set (Fin k)} {p q s : HeadPos k n}
    (hab : HeadFrame A p q) (hbc : HeadFrame B q s) (hC : A ∪ B ⊆ C) :
    HeadFrame C p s := by
  intro i hi
  have h1 : i ∉ A := fun h => hi (hC (Or.inl h))
  have h2 : i ∉ B := fun h => hi (hC (Or.inr h))
  rw [hbc i h2, hab i h1]

theorem regValue_frame {k d n : ℕ} (R : HeadReg k d) {A : Set (Fin k)}
    {p q : HeadPos k n} (hf : HeadFrame A p q) (hR : ∀ j, R j ∉ A) :
    V R q = V R p := by
  unfold headRegValue
  apply Finset.sum_congr rfl
  intro j _
  rw [hf _ (hR j)]

theorem transfer_read {k : ℕ} (w : List Bool) (i : Fin k)
    (u : HeadPos k w.length) :
    TransferReturns w (.read i) u
      (fun a v => v = u ∧ a = headMarkInput (HolzerRead w (u i))) :=
  ⟨⟨_, _, HeadExec.read i u⟩, fun r v h => by
    obtain ⟨h1, h2⟩ := (headExec_read_iff w i u v r).mp h
    exact ⟨h2, h1⟩⟩

theorem transfer_shift {k d : ℕ} (X : HeadReg k d) (w : List Bool)
    (p : HeadPos k w.length) (hfit : V X p + 1 < headCap w.length d) :
    TransferReturns w (uniformShift true X) p
      (fun _ q => HeadFrame (H X) p q ∧ V X q = V X p + 1) := by
  obtain ⟨q, hf, hv⟩ := uniformRegValue_exists X p (V X p + 1) hfit
  have hq : HeadExec w (uniformShift true X) p () q :=
    (uniformShift_iff true X w p q).mpr ⟨hf, by rw [hv]; simp [uniformDelta]⟩
  refine ⟨⟨(), q, hq⟩, fun r v h => ?_⟩
  obtain ⟨hf', hv'⟩ := (uniformShift_iff true X w p v).mp h
  refine ⟨hf', ?_⟩
  simp [uniformDelta] at hv'
  omega

theorem transfer_move {k : ℕ} (i : Fin k) (m : Move) (w : List Bool)
    (u : HeadPos k w.length) :
    TransferReturns w (headInputMove i m) u
      (fun _ v => HeadFrame {i} u v ∧
        (v i).val = min (m.apply (u i).val) (w.length+1)) :=
  transfer_returns_contract (headInputMove_holds k i m) w u trivial

/-- The unary run scan: totality, frame, register and position contract. -/
theorem uniformUnaryRun_returns {k d : ℕ} (R : HeadReg k d) (i : Fin k)
    (hi : i ∉ H R) (w : List Bool) (p : HeadPos k w.length)
    (hj : 1 ≤ (p i).val) (c : ℕ)
    (hc : leadTrues (w.drop ((p i).val - 1)) = c)
    (hfit : V R p + c < headCap w.length d) :
    TransferReturns w (uniformUnaryRun R i) p (fun _ q =>
      HeadFrame (H R ∪ {i}) p q ∧ V R q = V R p + c ∧
        (q i).val = (p i).val + c) := by
  unfold uniformUnaryRun
  refine transfer_returns_loop (uniformUnaryRunBody R i)
    (fun _ u => HeadFrame (H R ∪ {i}) p u ∧ (p i).val ≤ (u i).val ∧
      (u i).val - (p i).val ≤ c ∧
      V R u = V R p + ((u i).val - (p i).val))
    (fun _ u => w.length + 1 - (u i).val) _ ?_ () p
    ⟨fun _ _ => rfl, le_refl _, by omega, by simp⟩
  rintro _ u ⟨hfu, hpu, hec, hvu⟩
  have hsym := read_step w p u i hj hpu
  have hlead : leadTrues ((w.drop ((p i).val-1)).drop ((u i).val-(p i).val)) =
      c - ((u i).val - (p i).val) := by
    rw [leadTrues_drop _ _ (by omega), hc]
  unfold uniformUnaryRunBody
  refine transfer_returns_bind (transfer_read w i u) ?_
  rintro a v ⟨hv, ha⟩
  rw [hv]
  subst ha
  by_cases hs : symOf ((w.drop ((p i).val-1)).drop ((u i).val-(p i).val)) = .bit true
  · have hpos := symOf_true_lead hs
    rw [hlead] at hpos
    have hmark : headMarkInput (HolzerRead w (u i)) = .bit true := by
      rw [hsym]; exact hs
    have hle := read_bit_le w (u i) true hmark
    rw [ite_eq_left hmark]
    refine transfer_returns_bind
      (transfer_shift (k := k) R w u (by omega)) ?_
    rintro _ v1 ⟨hf1, hv1⟩
    refine transfer_returns_bind (transfer_move i .right w v1) ?_
    rintro _ v2 ⟨hf2, hp2⟩
    apply transfer_returns_ret
    have hi1 : v1 i = u i := hf1 i (fun h => hi h)
    have hi2 : (v2 i).val = (u i).val + 1 := by
      rw [hp2, hi1]
      simp [Move.apply]
      omega
    have hvv : V R v2 = V R v1 :=
      regValue_frame R hf2 (fun j hj' =>
        hi ⟨j, Set.mem_singleton_iff.mp hj'⟩)
    have hF1 : HeadFrame (H R ∪ {i}) p v1 := headFrame_trans hfu hf1
      (fun x hx => by
        rcases hx with hx | hx
        · exact hx
        · exact Or.inl hx)
    have hF2 : HeadFrame (H R ∪ {i}) p v2 := headFrame_trans hF1 hf2
      (fun x hx => by
        rcases hx with hx | hx
        · exact hx
        · exact Or.inr hx)
    exact ⟨⟨hF2, by omega, by omega, by omega⟩, by omega⟩
  · have hmark : headMarkInput (HolzerRead w (u i)) ≠ .bit true := by
      rw [hsym]; exact hs
    rw [ite_eq_right hmark]
    apply transfer_returns_ret
    have h0 := lead_of_not_true hs
    rw [hlead] at h0
    refine ⟨hfu, ?_, ?_⟩ <;> omega

/-- One unary field: totality and exact outcome. -/
theorem uniformUnaryField_returns {k d : ℕ} (R : HeadReg k d) (i : Fin k)
    (hi : i ∉ H R) (w : List Bool) (p : HeadPos k w.length)
    (hj : 1 ≤ (p i).val) (c : ℕ)
    (hc : leadTrues (w.drop ((p i).val - 1)) = c)
    (hfit : V R p + c < headCap w.length d) :
    TransferReturns w (uniformUnaryField R i) p (fun s q =>
      HeadFrame (H R ∪ {i}) p q ∧ V R q = V R p + c ∧
        (s = true ↔ (afterField (w.drop ((p i).val-1))).isSome = true) ∧
        (s = true → (q i).val = (p i).val + c + 1)) := by
  unfold uniformUnaryField
  refine transfer_returns_bind (uniformUnaryRun_returns R i hi w p hj c hc hfit) ?_
  rintro _ v1 ⟨hf1, hv1, hp1⟩
  refine transfer_returns_bind (transfer_read w i v1) ?_
  rintro a v ⟨hv, ha⟩
  rw [hv]
  subst ha
  have hsym := read_step w p v1 i hj (by omega)
  have hd : (v1 i).val - (p i).val = c := by omega
  rw [hd] at hsym
  have hcases := lead_drop_cases (w.drop ((p i).val-1))
  rw [hc] at hcases
  rcases hcases with ⟨h1, h2⟩ | ⟨u, h1, h2⟩
  · have hmark : headMarkInput (HolzerRead w (v1 i)) ≠ .bit false := by
      rw [hsym, h1]; simp [symOf]
    rw [ite_eq_right hmark]
    apply transfer_returns_ret
    refine ⟨hf1, hv1, ?_, ?_⟩
    · simp [h2]
    · intro h
      cases h
  · have hmark : headMarkInput (HolzerRead w (v1 i)) = .bit false := by
      rw [hsym, h1]; simp [symOf]
    have hle := read_bit_le w (v1 i) false hmark
    rw [ite_eq_left hmark]
    refine transfer_returns_bind (transfer_move i .right w v1) ?_
    rintro _ v2 ⟨hf2, hp2⟩
    apply transfer_returns_ret
    have hi2 : (v2 i).val = (p i).val + c + 1 := by
      rw [hp2]
      simp [Move.apply]
      omega
    have hvv : V R v2 = V R v1 :=
      regValue_frame R hf2 (fun j hj' =>
        hi ⟨j, Set.mem_singleton_iff.mp hj'⟩)
    have hF2 : HeadFrame (H R ∪ {i}) p v2 := headFrame_trans hf1 hf2
      (fun x hx => by
        rcases hx with hx | hx
        · exact hx
        · exact Or.inr hx)
    refine ⟨hF2, by omega, ?_, fun _ => hi2⟩
    simp [h2]

theorem layout_reg_notMem {k d m : ℕ} (L : UniformRegLayout k d m) {i j : Fin m}
    (h : i ≠ j) (t : Fin d) : L.reg i t ∉ H (L.reg j) := by
  rintro ⟨b, hb⟩
  exact L.apart i j h t b hb.symm

theorem regTail_heads_sub {k d r : ℕ} (L : UniformRegLayout k d (r + 1)) :
    L.tail.heads ⊆ L.heads := fun _ ⟨j, hj⟩ => ⟨j.succ, hj⟩

theorem reg_zero_notMem_tail {k d r : ℕ} (L : UniformRegLayout k d (r + 1))
    (t : Fin d) : L.reg 0 t ∉ L.tail.heads := by
  rintro ⟨j, b, hb⟩
  exact L.apart 0 j.succ (Fin.succ_ne_zero j).symm t b hb.symm

theorem inputHeads_sub_first {k d r : ℕ} (L : UniformInputLayout k d (r + 1)) :
    H (L.registers.reg 0) ∪ {L.readHead} ⊆ uniformInputHeads L := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl ⟨0, hx⟩
  · exact Or.inr hx

theorem inputHeads_tail_sub {k d r : ℕ} (L : UniformInputLayout k d (r + 1)) :
    uniformInputHeads L.tail ⊆ uniformInputHeads L := by
  intro x hx
  have hx' : x ∈ L.registers.tail.heads ∪ {L.readHead} := hx
  rcases hx' with hx' | hx'
  · exact Or.inl (regTail_heads_sub L.registers hx')
  · exact Or.inr hx'

theorem uniformParseFields_returns {k d : ℕ} (hd : 0 < d) :
    ∀ (r : ℕ) (L : UniformInputLayout k d r) (w : List Bool)
      (p : HeadPos k w.length),
      1 ≤ (p L.readHead).val → (∀ i, V (L.registers.reg i) p = 0) →
      TransferReturns w (uniformParseFields L) p (fun b q =>
        HeadFrame (uniformInputHeads L) p q ∧
        (b = true ↔
          (tupleParse r (w.drop ((p L.readHead).val-1))).isSome = true) ∧
        ∀ l, tupleParse r (w.drop ((p L.readHead).val-1)) = some l →
          ∀ i : Fin r, V (L.registers.reg i) q = l.getD i 0) := by
  intro r
  induction r with
  | zero =>
      intro L w p hj hz
      change TransferReturns w (headBind (.read L.readHead)
        fun a => .ret (decide (a = .rightEnd))) p _
      refine transfer_returns_bind (transfer_read w L.readHead p) ?_
      rintro a v ⟨hv, ha⟩
      rw [hv]
      subst ha
      apply transfer_returns_ret
      refine ⟨fun _ _ => rfl, ?_, ?_⟩
      · rw [read_symOf w _ hj]
        generalize w.drop ((p L.readHead).val-1) = t
        cases t <;> simp [symOf, tupleParse]
      · intro l _ i
        exact i.elim0
  | succ r ih =>
      intro L w p hj hz
      have hrh : L.readHead ∉ H (L.registers.reg 0) := fun h => L.readFresh ⟨0, h⟩
      have hfit : V (L.registers.reg 0) p +
          leadTrues (w.drop ((p L.readHead).val-1)) < headCap w.length d := by
        rw [hz 0]
        have h1 := leadTrues_le_length (w.drop ((p L.readHead).val-1))
        have h2 : (w.drop ((p L.readHead).val-1)).length ≤ w.length := by simp
        have h3 : w.length + 2 ≤ headCap w.length d := by
          unfold headCap
          calc w.length + 2 = (w.length+2)^1 := (pow_one _).symm
            _ ≤ (w.length+2)^d := Nat.pow_le_pow_right (by omega) hd
        omega
      change TransferReturns w (headBind (uniformUnaryField
        (L.registers.reg (0 : Fin (r+1))) L.readHead) fun ok =>
        if ok then uniformParseFields L.tail else .ret false) p _
      refine transfer_returns_bind (uniformUnaryField_returns
        (L.registers.reg 0) L.readHead hrh w p hj _ rfl hfit) ?_
      rintro s v ⟨hf1, hv1, hs, hp1⟩
      by_cases hsT : s = true
      · rw [ite_eq_left hsT]
        have hjv : 1 ≤ (v L.readHead).val := by rw [hp1 hsT]; omega
        have hzv : ∀ i : Fin r, V (L.tail.registers.reg i) v = 0 := fun i => by
          change V (L.registers.reg i.succ) v = 0
          rw [regValue_frame (L.registers.reg i.succ) hf1 (fun j hj' => by
            rcases hj' with hj' | hj'
            · exact layout_reg_notMem L.registers (Fin.succ_ne_zero i) j hj'
            · exact L.readFresh ⟨i.succ, j, Set.mem_singleton_iff.mp hj'⟩)]
          exact hz i.succ
        have hIH := ih L.tail w v hjv hzv
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hs.mp hsT)
        have hdu : w.drop ((v L.readHead).val-1) = u := by
          have := afterField_drop _ _ hu
          rw [this, List.drop_drop, hp1 hsT]
          congr 1
          omega
        refine transfer_returns_weaken hIH ?_
        rintro b q ⟨hfq, hb, hl⟩
        have hb' : b = true ↔ (tupleParse r u).isSome = true := by
          rw [← hdu]; exact hb
        have hparse : tupleParse (r+1) (w.drop ((p L.readHead).val-1)) =
            (tupleParse r u).map
              (leadTrues (w.drop ((p L.readHead).val-1)) :: ·) := by
          simp only [tupleParse, hu]
        refine ⟨headFrame_trans hf1 hfq (Set.union_subset
          (inputHeads_sub_first L) (inputHeads_tail_sub L)), ?_, ?_⟩
        · rw [hparse, Option.isSome_map]
          exact hb'
        · intro l hlp i
          rw [hparse] at hlp
          obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hlp
          have hl'' := hl l' (by
            change tupleParse r (w.drop ((v L.readHead).val-1)) = some l'
            rw [hdu]; exact hl')
          refine Fin.cases ?_ (fun i' => ?_) i
          · change V (L.registers.reg 0) q = _
            rw [regValue_frame (L.registers.reg 0) hfq (fun j hj' => by
              rcases hj' with hj' | hj'
              · exact reg_zero_notMem_tail L.registers j hj'
              · exact hrh ⟨j, Set.mem_singleton_iff.mp hj'⟩), hv1, hz 0]
            simp
          · have := hl'' i'
            change V (L.tail.registers.reg i') q = _
            simpa using this
      · rw [ite_eq_right hsT]
        apply transfer_returns_ret
        have hnone : afterField (w.drop ((p L.readHead).val-1)) = none := by
          cases h : afterField (w.drop ((p L.readHead).val-1)) with
          | none => rfl
          | some u =>
              exact absurd (hs.mpr (by simp [h])) hsT
        refine ⟨fun x hx => hf1 x (fun h => hx (inputHeads_sub_first L h)), ?_, ?_⟩
        · simp [tupleParse, hnone]
        · intro l hl
          simp [tupleParse, hnone] at hl

theorem transfer_clear {k d : ℕ} (X : HeadReg k d) (w : List Bool)
    (p : HeadPos k w.length) :
    TransferReturns w (uniformClear X) p
      (fun _ q => HeadFrame (H X) p q ∧ V X q = 0) :=
  transfer_returns_contract (headClearDigits_spec X) w p trivial

theorem transfer_rewind {k : ℕ} (i : Fin k) (w : List Bool)
    (p : HeadPos k w.length) :
    TransferReturns w (uniformInputRewind i) p
      (fun _ q => HeadFrame {i} p q ∧ (q i).val = 0) := by
  obtain ⟨r, q, h⟩ := ((headDigitSeek_spec false i).2 w p trivial).1
  have h' : HeadExec w (uniformInputRewind i) p () q := by
    cases r
    exact h
  exact ⟨⟨(), q, h'⟩, fun r v hv => by
    cases r
    exact (uniformInputRewind_iff i w p v).mp hv⟩

theorem uniformClearFields_returns {k d : ℕ} :
    ∀ (r : ℕ) (L : UniformRegLayout k d r) (w : List Bool)
      (p : HeadPos k w.length),
      TransferReturns w (uniformClearFields L) p
        (fun _ q => HeadFrame L.heads p q ∧ ∀ i, V (L.reg i) q = 0) := by
  intro r
  induction r with
  | zero =>
      intro L w p
      apply transfer_returns_ret
      exact ⟨fun _ _ => rfl, fun i => i.elim0⟩
  | succ r ih =>
      intro L w p
      change TransferReturns w (headSeq (uniformClear (L.reg (0 : Fin (r+1))))
        (uniformClearFields L.tail)) p _
      refine transfer_returns_bind (transfer_clear (L.reg 0) w p) ?_
      rintro _ u1 ⟨hf1, hv1⟩
      refine transfer_returns_weaken (ih L.tail w u1) ?_
      rintro _ q ⟨hf2, hz⟩
      refine ⟨headFrame_trans hf1 hf2 (Set.union_subset
        (fun x hx => ⟨0, hx⟩) (regTail_heads_sub L)), ?_⟩
      intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · show V (L.reg 0) q = 0
        rw [regValue_frame (L.reg 0) hf2 (fun j => reg_zero_notMem_tail L j)]
        exact hv1
      · exact hz i'

/-- The one-pass tuple parser: totality, frame, Boolean and register
contents are determined by the pure list parser. -/
theorem uniformParseTuple_returns {k d r : ℕ} (hd : 0 < d)
    (L : UniformInputLayout k d r) (w : List Bool) (p : HeadPos k w.length) :
    TransferReturns w (uniformParseTuple L) p (fun b q =>
      HeadFrame (uniformInputHeads L) p q ∧
      (b = true ↔ (tupleParse r w).isSome = true) ∧
      ∀ l, tupleParse r w = some l →
        ∀ i : Fin r, V (L.registers.reg i) q = l.getD i 0) := by
  unfold uniformParseTuple
  refine transfer_returns_bind (uniformClearFields_returns r L.registers w p) ?_
  rintro _ p1 ⟨hf1, hz1⟩
  refine transfer_returns_bind (transfer_rewind L.readHead w p1) ?_
  rintro _ p2 ⟨hf2, hp2⟩
  refine transfer_returns_bind (transfer_move L.readHead .right w p2) ?_
  rintro _ p3 ⟨hf3, hp3⟩
  have hpos : (p3 L.readHead).val = 1 := by
    rw [hp3, hp2]
    simp [Move.apply]
  have hnot : ∀ (i : Fin r) (j : Fin d), L.registers.reg i j ∉ ({L.readHead} : Set (Fin k)) :=
    fun i j h => L.readFresh ⟨i, j, Set.mem_singleton_iff.mp h⟩
  have hz3 : ∀ i, V (L.registers.reg i) p3 = 0 := fun i => by
    rw [regValue_frame _ hf3 (hnot i), regValue_frame _ hf2 (hnot i)]
    exact hz1 i
  have hsubA : L.registers.heads ⊆ uniformInputHeads L := fun x hx => Or.inl hx
  have hsubB : ({L.readHead} : Set (Fin k)) ⊆ uniformInputHeads L :=
    fun x hx => Or.inr hx
  refine transfer_returns_weaken
    (uniformParseFields_returns hd r L w p3 (by omega) hz3) ?_
  rintro b q ⟨hfq, hb, hl⟩
  rw [hpos] at hb hl
  simp only [Nat.sub_self, List.drop_zero] at hb hl
  refine ⟨?_, hb, hl⟩
  have hF1 := headFrame_trans hf1 hf2 (Set.union_subset hsubA hsubB)
  have hF2 := headFrame_trans hF1 hf3 (Set.union_subset (le_refl _) hsubB)
  exact headFrame_trans hF2 hfq (Set.union_subset (le_refl _) (le_refl _))

end Agafonov.Holzer
