/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3RowBlocks
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3SerialRatio
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Row gain and serial clock

Álvarez, Becher and Carton, JCSS 103 (2019), Theorem 1.
The finite-state clock retains only the unfinished block. Exact
complete-block output implies acceptance, slice injection, and
the strict rate bound.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- Theorem 1: a finite clock buffer. The two primary lengths
are bounded by the number of elapsed physical transitions. -/
abbrev RowBuffer (a k : ℕ) :=
  {b : ℕ × (List (Fin a) × List (Fin a)) //
    b.1 < k ∧ b.2.1.length + b.2.2.length ≤ b.1}

/-- Finite index combining the current block position and the words collected so far. -/
def rowBufferIndex {a k : ℕ} (b : RowBuffer a k) : Fin k × RowRecord a k := by
  have hp := b.property.1
  have hlen := b.property.2
  exact (⟨b.val.1,hp⟩,rowEncode b.val.2.1 b.val.2.2 (by omega) (by omega))

theorem row_buffer_index_inj {a k : ℕ} :
    Function.Injective (rowBufferIndex (a := a) (k := k)) := by
  intro b c h
  have hp : b.val.1 = c.val.1 := congrArg (fun z : Fin k × RowRecord a k => z.1.val) h
  have hw := congrArg (fun z : Fin k × RowRecord a k => rowDecode z.2) h
  have hw' : b.val.2 = c.val.2 := by
    simpa only [rowBufferIndex,row_decode_encode] using hw
  exact Subtype.ext (Prod.ext hp hw')

/-- Enumeration of bounded row buffers via their finite index. -/
local instance (a k : ℕ) : Fintype (RowBuffer a k) :=
  Fintype.ofInjective rowBufferIndex row_buffer_index_inj

/-- Start a row buffer with position zero and two empty words. -/
def rowEmpty {a k : ℕ} (hk : 0 < k) : RowBuffer a k :=
  ⟨(0,([],[])),hk,Nat.zero_le _⟩

/-- Append a primary letter to the appropriate row word. -/
def rowAdd {a base q : ℕ} (p s : Fin q) (c : Fin a ⊕ Fin base)
    (w : List (Fin a) × List (Fin a)) : List (Fin a) × List (Fin a) :=
  match c with
  | .inl z => if s=p then (w.1++[z],w.2) else (w.1,w.2++[z])
  | .inr _ => w

theorem row_add_length {a base q : ℕ} (p s : Fin q) (c : Fin a ⊕ Fin base)
    (w : List (Fin a) × List (Fin a)) :
    (rowAdd p s c w).1.length+(rowAdd p s c w).2.length ≤ w.1.length+w.2.length+1 := by
  cases c with
  | inl z =>
      by_cases hp : s=p
      · simp only [rowAdd,ite_eq_left hp,List.length_append,List.length_singleton]
        omega
      · simp only [rowAdd,ite_eq_right hp,List.length_append,List.length_singleton]
        omega
  | inr z =>
      exact Nat.le_succ _

/-- Theorem 1: append a primary letter if appropriate; emit one
complete codeword at a physical boundary, including empty-primary blocks. -/
def rowBufferStep {a base q k : ℕ} (hk : 0 < k) (p s : Fin q)
    (code : RowRecord a k → List (Fin a)) (buffer : RowBuffer a k)
    (c : Fin a ⊕ Fin base) : RowBuffer a k × List (Fin a) := by
  let w := rowAdd p s c buffer.val.2
  have hw : w.1.length+w.2.length ≤ buffer.val.1+1 := by
    have h := row_add_length p s c buffer.val.2
    have hb := buffer.property.2
    change w.1.length+w.2.length ≤ buffer.val.2.1.length+buffer.val.2.2.length+1 at h
    omega
  if h : buffer.val.1+1=k then
    exact (rowEmpty hk,code (rowEncode w.1 w.2 (by omega) (by omega)))
  else
    have hb := buffer.property.1
    exact (⟨(buffer.val.1+1,w),by omega,hw⟩,[])

/-- Theorem 1: numbered finite control, preserving the scheduled
tape even at unreachable buffer states. -/
def rowClockMachine {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) :
    SerialTransducer a base a (Fin (Fintype.card (Fin q × RowBuffer a k))) where
  driver :=
    { start := Fintype.equivFin (Fin q × RowBuffer a k) (M.start,rowEmpty hk)
      table := fun s =>
        let e := Fintype.equivFin (Fin q × RowBuffer a k)
        let z := e.symm s
        match M.table z.1 with
        | .inl f => .inl (fun c =>
            some (e (f c,(rowBufferStep (base := base) hk p z.1 code z.2 (.inl c)).1)))
        | .inr f => .inr (fun c =>
            some (e (f c,(rowBufferStep hk p z.1 code z.2 (.inr c)).1))) }
  emit s c :=
    let z := (Fintype.equivFin (Fin q × RowBuffer a k)).symm s
    (rowBufferStep hk p z.1 code z.2 c).2

/-- Theorem 1: exact simulation of the original cursors and the
output of all complete physical blocks. -/
def RowClockRun {a base q s k : ℕ} (M : CompleteDriver a base (Fin q))
    (p : Fin q) (code : RowRecord a k → List (Fin a))
    (C : SerialTransducer a base a (Fin s)) : Prop :=
  ∀ (x : ℕ → Fin a) (y : ℕ → Fin base) (t : ℕ), ∃ c,
    C.run x y t = some c ∧
    c.cursor.left = (M.run x y t).left ∧ c.cursor.right = (M.run x y t).right ∧
    c.out = (rowRecords M p x y k (t/k)).flatMap code

private theorem row_cursors_mono {a base q : ℕ} (M : CompleteDriver a base (Fin q))
    (x : ℕ → Fin a) (y : ℕ → Fin base) :
    Monotone (fun t => (M.run x y t).left) ∧ Monotone (fun t => (M.run x y t).right) := by
  constructor
  · apply monotone_nat_of_le_succ
    intro t
    change (M.run x y t).left ≤ (M.next x y (M.run x y t)).left
    cases ht : M.table (M.run x y t).state <;> simp [CompleteDriver.next,ht]
  · apply monotone_nat_of_le_succ
    intro t
    change (M.run x y t).right ≤ (M.next x y (M.run x y t)).right
    cases ht : M.table (M.run x y t).state <;> simp [CompleteDriver.next,ht]

/-- Theorem 1: complete nonempty codewords and both unbounded
driver cursors imply acceptance. -/
theorem row_clock_accepts {a base q s k : ℕ} (M : CompleteDriver a base (Fin q))
    (p : Fin q) (hk : 0 < k) (code : RowRecord a k → List (Fin a))
    (hne : ∀ e, code e ≠ []) (C : SerialTransducer a base a (Fin s))
    (hc : RowClockRun M p code C) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (hp : M.toSerial.Productive x y) : C.Accepts x y := by
  constructor
  · intro t
    obtain ⟨c,hr,_,_,_⟩ := hc x y t
    rw [hr]
    rfl
  · intro N
    obtain ⟨t,c,hr,hl,hh⟩ := hp.2 N
    rw [CompleteDriver.toSerial_run] at hr
    have he := Option.some.inj hr
    rw [← he] at hl hh
    let T := max t (N*k)
    obtain ⟨d,hd,hdl,hdr,hout⟩ := hc x y T
    have hm := row_cursors_mono M x y
    have hTl : t ≤ T := le_max_left _ _
    have hTk : N*k ≤ T := le_max_right _ _
    have hnum : N ≤ T/k := (Nat.le_div_iff_mul_le hk).mpr hTk
    refine ⟨T,d,hd,?_,?_,?_⟩
    · rw [hdl]
      exact hl.trans (hm.1 hTl)
    · rw [hdr]
      exact hh.trans (hm.2 hTl)
    · rw [hout]
      exact hnum.trans (row_records_output_ge M p x y k (T/k) code hne)

/-- Theorem 1: equal accepting output streams force equal primary
streams by common physical boundaries and causal replay. -/
theorem row_clock_slice {a base q s k : ℕ} (M : CompleteDriver a base (Fin q))
    (p : Fin q) (hk : 0 < k) (code : RowRecord a k → List (Fin a))
    (hfree : PrefixFree code) (hne : ∀ e, code e ≠ [])
    (C : SerialTransducer a base a (Fin s)) (hc : RowClockRun M p code C) :
    C.SliceCompressor := by
  intro x x' y z hx hx'
  funext i
  obtain ⟨t,c,hr,hl,_,_⟩ := hx.1.2 (i+1)
  obtain ⟨d,hd,hdl,_,_⟩ := hc x y t
  have he := Option.some.inj (hr.symm.trans hd)
  rw [he,hdl] at hl
  let n := t+1
  have hT : t ≤ n*k := by
    have h := Nat.mul_le_mul_left (t+1) (show 1 ≤ k by omega)
    rw [Nat.mul_one] at h
    exact (Nat.le_succ t).trans h
  have hleft : i+1 ≤ (M.run x y (n*k)).left :=
    hl.trans ((row_cursors_mono M x y).1 hT)
  obtain ⟨u,hu,_,_,hout⟩ := hc x y (n*k)
  obtain ⟨v,hv,_,_,hout'⟩ := hc x' y (n*k)
  have hdiv : n*k/k=n := Nat.mul_div_cancel _ hk
  rw [hdiv] at hout hout'
  have hz := hx.2 (n*k) u hu
  have hz' := hx'.2 (n*k) v hv
  rw [hout] at hz
  rw [hout'] at hz'
  have hlen : (rowRecords M p x y k n).length =
      (rowRecords M p x' y k n).length := by simp
  have hrec := row_coded_records_eq code hfree hne _ _ hlen z hz hz'
  obtain ⟨hcursor,hprefix⟩ := row_records_replay M p x x' y k n hrec
  have hi : i < (M.run x y (n*k)).left := by omega
  have hi' : i < (M.run x' y (n*k)).left := by rw [← hcursor]; exact hi
  have h := congrArg (fun w : List (Fin a) => w[i]?) hprefix
  simp only [prefixList,List.getElem?_ofFn,dite_eq_left hi,dite_eq_left hi'] at h
  exact Option.some.inj h

private theorem row_score_increment_le {a base q : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a base (Fin q)) (p : Fin q) (r : LetterDistribution a)
    (hr : ∀ c, 0 < r.prob c) (x : ℕ → Fin a) (y : ℕ → Fin base) (T : ℕ) :
    codingPrimaryRowScore M x y p r (T+1) ≤
      codingPrimaryRowScore M x y p r T + Real.log (a : ℝ) := by
  classical
  have haR : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have haP := zero_lt_one.trans haR
  rw [row_score_succ]
  by_cases hp : (M.run x y T).state=p
  · rw [ite_eq_left hp]
    apply add_le_add le_rfl
    apply Real.log_le_log (mul_pos haP (hr _))
    calc
      _ ≤ (a : ℝ)*1 := mul_le_mul_of_nonneg_left (r.prob_le_one _) haP.le
      _ = _ := mul_one _
  · rw [ite_eq_right hp]
    exact add_le_add le_rfl (Real.log_pos haR).le

private theorem row_score_gap {a base q : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a base (Fin q)) (p : Fin q) (r : LetterDistribution a)
    (hr : ∀ c, 0 < r.prob c) (x : ℕ → Fin a) (y : ℕ → Fin base) (T n : ℕ) :
    codingPrimaryRowScore M x y p r (T+n) ≤
      codingPrimaryRowScore M x y p r T + (n : ℝ)*Real.log (a : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ,Nat.cast_succ]
      have h := row_score_increment_le ha M p r hr x y (T+n)
      linarith only [ih,h]

/-- Theorem 1: cofinal physical-time gain beats a fixed residual
charge and a header budget of one quarter of the gain. -/
theorem row_rate_of_charge {a base q s : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a base (Fin q)) (p : Fin q) (r : LetterDistribution a)
    (x : ℕ → Fin a) (y : ℕ → Fin base) (g B : ℝ) (hg : 0 < g)
    (C : SerialTransducer a base a (Fin s)) (hacc : C.Accepts x y)
    (hgain : ∀ N : ℕ, ∃ n ≥ N, g*(n : ℝ) ≤ codingPrimaryRowScore M x y p r n)
    (hcharge : ∀ n : ℕ, ∃ c, C.run x y n = some c ∧ c.cursor.left ≤ n ∧
      (c.out.length : ℝ)*Real.log (a : ℝ) ≤
        (c.cursor.left : ℝ)*Real.log (a : ℝ) + (g/4)*(n : ℝ) -
          codingPrimaryRowScore M x y p r n + B) :
    C.normalizedRatio ha ha x y < 1 := by
  classical
  let L := Real.log (a : ℝ)
  have haR : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hL : 0 < L := Real.log_pos haR
  let v : ℝ := 1-g/(2*L)
  have hv : ENNReal.ofReal v < 1 :=
    ENNReal.ofReal_lt_one.mpr (sub_lt_self _ (div_pos hg (mul_pos (by norm_num) hL)))
  have hfactor : ENNReal.ofReal (Real.log (a : ℝ)/Real.log (a : ℝ))=1 := by
    change ENNReal.ofReal (L/L)=1
    rw [div_self hL.ne',ENNReal.ofReal_one]
  obtain ⟨T,hT⟩ := exists_nat_gt (4*B/g)
  have hTB := (div_lt_iff₀ hg).mp hT
  unfold SerialTransducer.normalizedRatio
  rw [ite_eq_left hacc]
  refine lt_of_le_of_lt ?_ hv
  apply liminf_le_of_frequently_le'
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hs⟩ := hgain (max N (max T 1))
  obtain ⟨c,hc,hl,hcost⟩ := hcharge n
  have hnT : T ≤ n := (le_max_left T 1).trans ((le_max_right N (max T 1)).trans hn)
  have hnpos : 0 < n := (Nat.succ_pos 0).trans_le
    ((le_max_right T 1).trans ((le_max_right N (max T 1)).trans hn))
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hnTR : (T : ℝ) ≤ n := by exact_mod_cast hnT
  have hmul := mul_le_mul_of_nonneg_right hnTR hg.le
  have hB : B ≤ (g/4)*(n : ℝ) := by nlinarith only [hTB,hmul]
  change (c.out.length : ℝ)*L ≤
    (c.cursor.left : ℝ)*L+(g/4)*(n : ℝ)-codingPrimaryRowScore M x y p r n+B at hcost
  have hnet : (c.out.length : ℝ)*L ≤
      (c.cursor.left : ℝ)*L-(g/2)*(n : ℝ) := by nlinarith only [hcost,hs,hB]
  have hpos : 0 < c.cursor.left := by
    by_contra hh
    have hz : c.cursor.left=0 := by omega
    rw [hz,Nat.cast_zero,zero_mul] at hnet
    have ho : 0 ≤ (c.out.length : ℝ)*L := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hn' : 0 < (g/2)*(n : ℝ) := mul_pos (by positivity) hnR
    linarith only [hnet,ho,hn']
  have hpR : 0 < (c.cursor.left : ℝ) := Nat.cast_pos.mpr hpos
  have hlR : (c.cursor.left : ℝ) ≤ n := by exact_mod_cast hl
  have hgmul := mul_le_mul_of_nonneg_left hlR (show 0 ≤ g/2 by positivity)
  have hnet' : (c.out.length : ℝ)*L ≤
      (c.cursor.left : ℝ)*(L-g/2) := by nlinarith only [hnet,hgmul]
  have he : (1-g/(2*L))*(c.cursor.left : ℝ)*L =
      (c.cursor.left : ℝ)*(L-g/2) := by field_simp [hL.ne']
  have hratio : (c.out.length : ℝ)/(c.cursor.left : ℝ) ≤ v := by
    apply (div_le_iff₀ hpR).mpr
    change (c.out.length : ℝ) ≤ (1-g/(2*L))*(c.cursor.left : ℝ)
    exact le_of_mul_le_mul_right (hnet'.trans_eq he.symm) hL
  refine ⟨n,(le_max_left N (max T 1)).trans hn,?_⟩
  simp only [hc,ite_eq_right hpos.ne',hfactor,one_mul]
  rw [← ENNReal.ofReal_natCast c.out.length,
    ← ENNReal.ofReal_natCast c.cursor.left,← ENNReal.ofReal_div_of_pos hpR]
  exact ENNReal.ofReal_le_ofReal hratio

/-- Theorem 1: the exact complete-record invariant implies the
rate estimate, charging at most k log a for the unfinished block. -/
theorem row_clock_rate {a base q s k : ℕ} (ha : 2 ≤ a)
    (M : CompleteDriver a base (Fin q)) (p : Fin q) (hp : M.leftSide p)
    (r : LetterDistribution a) (hr : ∀ c, 0 < r.prob c)
    (x : ℕ → Fin a) (y : ℕ → Fin base) (g : ℝ) (hg : 0 < g) (hk : 0 < k)
    (hheader : rowHeader a k ≤ (g / 4) * (k : ℝ))
    (hgain : ∀ N : ℕ, ∃ n ≥ N, g*(n : ℝ) ≤ codingPrimaryRowScore M x y p r n)
    (code : RowRecord a k → List (Fin a))
    (hcode : ∀ e, ((code e).length : ℝ)*Real.log (a : ℝ) ≤
      (((rowDecode e).1.length : ℝ)+((rowDecode e).2.length : ℝ))*Real.log (a : ℝ) +
        rowHeader a k - rowWordScore r (rowDecode e).1)
    (C : SerialTransducer a base a (Fin s)) (hc : RowClockRun M p code C)
    (hacc : C.Accepts x y) : C.normalizedRatio ha ha x y < 1 := by
  have haR : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hL := Real.log_pos haR
  apply row_rate_of_charge ha M p r x y g ((k : ℝ)*Real.log (a : ℝ)) hg C hacc hgain
  intro n
  obtain ⟨c,hc',hl,_,hout⟩ := hc x y n
  let j := n/k
  let u := j*k
  let v := n%k
  have hsum : u+v=n := Nat.div_add_mod' n k
  have hu : u ≤ n := by omega
  have hv : v < k := Nat.mod_lt n hk
  have hcur : c.cursor.left ≤ n := by
    rw [hl]
    have h := M.run_consumption x y n
    omega
  have hcost := row_records_charge M p hp r x y k j code hcode
  change (((rowRecords M p x y k (n/k)).flatMap code).length : ℝ)*Real.log (a : ℝ) ≤
    ((M.run x y u).left : ℝ)*Real.log (a : ℝ) +
      (j : ℝ)*rowHeader a k-codingPrimaryRowScore M x y p r u at hcost
  rw [← hout] at hcost
  have hgap := row_score_gap ha M p r hr x y u v
  rw [hsum] at hgap
  have hleftNat : (M.run x y u).left ≤ (M.run x y n).left :=
    (row_cursors_mono M x y).1 hu
  have hleftR : ((M.run x y u).left : ℝ) ≤ (c.cursor.left : ℝ) := by
    rw [hl]
    exact_mod_cast hleftNat
  have hleftmul := mul_le_mul_of_nonneg_right hleftR hL.le
  have hjNat : j*k ≤ n := Nat.div_mul_le_self n k
  have hj : (j : ℝ)*(k : ℝ) ≤ n := by exact_mod_cast hjNat
  have hh := mul_le_mul_of_nonneg_left hheader (Nat.cast_nonneg j)
  have hbudget := mul_le_mul_of_nonneg_left hj (show 0 ≤ g/4 by positivity)
  have hvR : (v : ℝ) ≤ k := by exact_mod_cast hv.le
  have hres := mul_le_mul_of_nonneg_right hvR hL.le
  refine ⟨c,hc',hcur,?_⟩
  nlinarith only [hcost,hgap,hleftmul,hh,hbudget,hres]

/-- A positive primary-row score gives an accepting compressor
on the two original tape alphabets. -/
theorem row_gain_of_clock_typed
    (hclock : ∀ (a base q k : ℕ) (hk : 0 < k)
      (M : CompleteDriver a base (Fin q)) (p : Fin q)
      (code : RowRecord a k → List (Fin a)),
      RowClockRun M p code (rowClockMachine hk M p code))
    {a base q : ℕ} (ha : 2 ≤ a)
    (x : ℕ → Fin a) (y : ℕ → Fin base) (M : CompleteDriver a base (Fin q))
    (p : Fin q) (r : LetterDistribution a) (g : ℝ)
    (hprod : M.toSerial.Productive x y) (hp : M.leftSide p)
    (hr : ∀ c, 0 < r.prob c) (hg : 0 < g)
    (hgain : ∀ N : ℕ, ∃ n ≥ N, g*(n : ℝ) ≤ codingPrimaryRowScore M x y p r n) :
    ∃ (s : ℕ) (C : SerialTransducer a base a (Fin s)),
      C.SliceCompressor ∧ C.Accepts x y ∧ C.normalizedRatio ha ha x y < 1 := by
  obtain ⟨k,hk,hheader⟩ := row_header_small a g hg
  obtain ⟨code,hfree,hne,hcode⟩ := row_physical_codebook ha hk r hr
  let C := rowClockMachine hk M p code
  have hc : RowClockRun M p code C := hclock a base q k hk M p code
  have hacc := row_clock_accepts M p hk code hne C hc x y hprod
  exact ⟨_,C,row_clock_slice M p hk code hfree hne C hc,hacc,
    row_clock_rate ha M p hp r hr x y g hg hk hheader hgain code hcode C hc hacc⟩

/-- The common-alphabet contract uses the untagged score at the marked
state, which agrees there with the typed primary score. -/
theorem row_gain_of_clock
    (hclock : ∀ (a base q k : ℕ) (hk : 0 < k)
      (M : CompleteDriver a base (Fin q)) (p : Fin q)
      (code : RowRecord a k → List (Fin a)),
      RowClockRun M p code (rowClockMachine hk M p code)) :
    RowGainCompilerStatement := by
  intro a ha x y q M p r g hprod hp hr hg hgain
  have h : ∀ N : ℕ, ∃ n ≥ N, g*(n : ℝ) ≤ codingPrimaryRowScore M x y p r n := by
    simpa only [codingPrimaryRowScore_common M x y p hp] using hgain
  obtain ⟨s,C,hC,hacc,hratio⟩ :=
    row_gain_of_clock_typed hclock ha x y M p r g hprod hp hr hg h
  exact ⟨a,ha,s,C,hC,hacc,hratio⟩

/-- Theorem 1: apply the repository's orientation reduction. -/
theorem imbalance_coding_of_clock
    (hclock : ∀ (a base q k : ℕ) (hk : 0 < k)
      (M : CompleteDriver a base (Fin q)) (p : Fin q)
      (code : RowRecord a k → List (Fin a)),
      RowClockRun M p code (rowClockMachine hk M p code)) :
    ImbalanceCodingStatement :=
  imbalanceCoding_of_row_compiler (row_gain_of_clock hclock)

end
end Agafonov.Becher.A3
