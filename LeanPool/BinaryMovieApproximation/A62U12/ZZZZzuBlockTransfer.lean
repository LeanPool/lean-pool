/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZztNonexplosion

/-! The entire distribution of the ideal register at consecutive crossings
is the original keep/shift kernel of CP10, including its zero transitions
and either starting color. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Family MeasureTheory Set
open scoped ENNReal NNReal
theorem slot_succ (b : Bool) (n : ℕ) :
    slot b (n + 1) = (!(slot b n).1, (slot b n).2 + (if (slot b n).1 then 1 else 0)) := by
  have phase (a : ℤ) : decide ((a + 1) % 2 = 1) = !decide (a % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  have count (a : ℤ) : (a + 1) / 2 = a / 2 + (if a % 2 = 1 then 1 else 0) := by
    split <;> omega
  cases b <;> apply Prod.ext
  · simpa [slot] using phase (n : ℤ)
  · simpa [slot] using count (n : ℤ)
  · simpa [slot, add_assoc, add_left_comm, add_comm] using phase ((n : ℤ) + 1)
  · simpa [slot, add_assoc, add_left_comm, add_comm] using count ((n : ℤ) + 1)
theorem slot_mono (b : Bool) (n m : ℕ) (h : m ≤ n) :
    (slot b m).2≤(slot b n).2 := by cases b <;> simp [slot] <;> omega
/-- Collect the required buffer histories at visits zero through `n`. -/
def hxSet (k : ℕ) (b : Bool) (x : ℕ → Buffer k) (n : ℕ) :=
  (Finset.range (n + 1)).image (fun m : ℕ => ((slot b m).2,x m))
/-- Recover the register at visit `m` from the initial phase and buffer sequence. -/
def regAt (k : ℕ) (b : Bool) (x : ℕ → Buffer k) (m : ℕ) : Reg k := ((slot b m).1,x m)
/-- Mass of a finite register block: uniform initial buffer times successive unrefreshed
transitions. -/
def blockMass (k : ℕ) (b : Bool) (x : ℕ → Buffer k) (n : ℕ) :=
  ENNReal.ofReal (unif (Buffer k)) * ∏ j ∈ Finset.range n,
    ENNReal.ofReal (old (appendPerm (2*k+1) (Word k)) (regAt k b x j) (regAt k b x (j+1)))
theorem register_history (k : ℕ) (b : Bool) (x : ℕ → Buffer k) (n : ℕ) :
    iid k (hist k (hxSet k b x n))=blockMass k b x n := by
  induction n with
  | zero =>
    have eq : hist k (hxSet k b x 0)={w | buffer k w (slot b 0).2=x 0} := by ext w;simp [hxSet,hist]
    rw [eq,initial_buffer];simp [blockMass]
  | succ n ih =>
    let r := (slot b (n:ℤ)).2
    let oldH := hxSet k b x n
    have has : (r,x n)∈oldH := Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr
      (Nat.lt_succ_self n),rfl⟩
    have before (p) (hp : p∈oldH) : p.1≤r := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp;apply slot_mono;exact Nat.le_of_lt_succ
          (Finset.mem_range.mp hj)
    have eq : hist k (hxSet k b x (n+1))=hist k oldH ∩ {w | buffer k w (slot b (n+1:ℕ)).2=x
      (n+1)} := by
      ext w;simp only [hxSet,Finset.range_add_one (n:=n+1),Finset.image_insert,hist,
          Finset.forall_mem_insert,
        mem_inter_iff,mem_ofPred_eq,oldH,and_comm]
    rw [eq,blockMass,Finset.prod_range_succ,←mul_assoc]
    change _=blockMass k b x n*_
    rw [←ih];change _=iid k (hist k oldH)*_
    have next := slot_succ b n
    by_cases C : (slot b (n:ℤ)).1=true
    · have e : (slot b (n+1:ℕ)).2=r+1 := by simpa [C,r] using congrArg Prod.snd next
      have nc : (slot b (n+1:ℕ)).1=false := by simpa [C] using congrArg Prod.fst next
      rw [e];simpa only [regAt,C,nc] using restart_row k r (x n) (x (n+1)) oldH has before
    · have C0 : (slot b (n:ℤ)).1=false := Bool.eq_false_iff.mpr C
      have e : (slot b (n+1:ℕ)).2=r := by simpa [C0,r] using congrArg Prod.snd next
      have nc : (slot b (n+1:ℕ)).1=true := by simpa [C0] using congrArg Prod.fst next
      rw [e];by_cases same : x (n+1)=x n
      · have eq' : hist k oldH ∩ {w | buffer k w r=x (n+1)}=hist k oldH :=
          inter_eq_left.mpr (fun w hw => (hw _ has).trans same.symm)
        rw [eq'];have nc' : (slot b ((n:ℤ)+1)).1=true := nc
        simp [regAt,C0,nc',old,same]
      · have eq' : hist k oldH ∩ {w | buffer k w r=x (n+1)}=∅ := by
          apply eq_empty_iff_forall_notMem.mpr;intro w hw;exact same (hw.2.symm.trans (hw.1 _ has))
        rw [eq'];have nc' : (slot b ((n:ℤ)+1)).1=true := nc
        simp [regAt,C0,nc',old,same]
/-- Read the first `n+1` visit buffers from a two-sided word environment. -/
def visitWords (k : ℕ) (b : Bool) (n : ℕ) (w : Env k) : Fin (n+1)→Buffer k :=
  fun i => buffer k w (slot b (i.val:ℤ)).2
/-- Extend the finite buffer list to all natural indices by zero beyond the list. -/
def pad {k n : ℕ} (v : Fin (n + 1) → Buffer k) : ℕ→Buffer k := fun i => if h :
    i<n+1 then v ⟨i,h⟩ else 0
theorem visitWords_meas (k b n) : Measurable (visitWords k b n) :=
  Measurable.of_eval (fun i : Fin (n+1) => mark_meas k (slot b i.val))
theorem visitWords_atom (k b n) (x : Fin (n + 1) → Buffer k) :
    ((iid k).map (visitWords k b n)) {x}=blockMass k b (pad x) n := by
  rw [Measure.map_apply (visitWords_meas ..) (measurableSet_singleton _),←register_history]
  congr 1;ext w
  change (visitWords k b n w=x) ↔ ∀ p∈hxSet k b (pad x) n,buffer k w p.1=p.2
  constructor
  · intro eq p hp;obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    simpa [visitWords,pad,Finset.mem_range.mp hi] using congrFun eq ⟨i,Finset.mem_range.mp hi⟩
  · intro h;funext i;have q := h _ (Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩)
    simpa [visitWords,pad,i.isLt] using q
end A62U12.Ideal
