/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegBasics
public import Mathlib.Tactic.FinCases

/-! # Guarded product, division, powers and logarithm
Holzer (2002), Lemma 7. All arithmetic uses fixed register embeddings
and finite-control loops. Register four is zero scratch at entry and exit. -/

@[expose] public section



namespace Agafonov.Holzer

local notation "V" => headRegValue
local notation "H" => headRegHeads

/-- Heads occupied by a fixed layout (Holzer, Lemma 7). -/
def UniformRegLayout.heads {k d m : ℕ} (L : UniformRegLayout k d m) : Set (Fin k) :=
  {i | ∃ j, i ∈ H (L.reg j)}

/-- Numerical values of all registers (Holzer, Lemma 7). -/
def UniformRegLayout.values {k d m n : ℕ} (L : UniformRegLayout k d m)
    (p : HeadPos k n) : Fin m → ℕ := fun i => V (L.reg i) p

/-- Functional register assignment in a numerical postcondition. -/
def uniformRegWrite {m : ℕ} (a : Fin m → ℕ) (i : Fin m) (v : ℕ) : Fin m → ℕ :=
  fun j => if j=i then v else a j

local notation "W" => uniformRegWrite

/-- The numerical seven-register state used in exact arithmetic contracts (Holzer, Lemma 7). -/
abbrev RV := Fin 7 → ℕ
/-- Register four is restored to zero by the guarded arithmetic macros (Holzer, Lemma 7). -/
def zeroTemp (a : RV) : Prop := a 4=0
local notation "Z" => zeroTemp
/-- Every numerical register is strictly below the common radix capacity (Holzer, Lemma 7). -/
def valid (c : ℕ) (a : RV) : Prop := ∀ j, a j<c

private theorem layout_unique {k d n : ℕ} (L : UniformRegLayout k d 7)
    {p q u : HeadPos k n} (hq : HeadFrame L.heads p q) (hu : HeadFrame L.heads p u)
    (he : L.values q = L.values u) : q=u := by
  classical
  funext i
  by_cases hi : i∈L.heads
  · obtain ⟨j,l,rfl⟩ := hi
    exact transfer_value_digits (L.reg j) (congrFun he j) l
  · exact (hq i hi).trans (hu i hi).symm

private theorem write_same {m : ℕ} (a : Fin m → ℕ) (i : Fin m) (v : ℕ) :
    W a i v i=v := by
  simp [uniformRegWrite]

private theorem write_twice {m : ℕ} (a : Fin m → ℕ) (i : Fin m) (u v : ℕ) :
    W (W a i u) i v=W a i v := by
  funext j
  by_cases h : j=i <;> simp [uniformRegWrite,h]

/-- Sound guarded execution and successful existence on the guard, with the outside frame (Holzer,
  Lemma 7). -/
def RegExact {k d : ℕ} (L : UniformRegLayout k d 7) (w : List Bool)
    (P : HeadProg k Unit) (I G : RV → Prop) (F : RV → RV) : Prop :=
  (∀ (p q : HeadPos k w.length), I (L.values p) → HeadExec w P p () q →
    G (L.values p) ∧ HeadFrame L.heads p q ∧ L.values q=F (L.values p)) ∧
  (∀ (p : HeadPos k w.length), I (L.values p) → G (L.values p) → ∃ q, HeadExec w P p () q)

section Contracts

variable {k d : ℕ} (L : UniformRegLayout k d 7) (w : List Bool)

local notation "A" => L.values
local notation "C" => headCap w.length d

private theorem val_valid (p : HeadPos k w.length) : valid C (A p) :=
  fun j => headRegValue_bound (L.reg j) p

/-- The exact guard and postcondition characterize execution because the framed numerical endpoint
  is unique. -/
theorem rex_iff {P : HeadProg k Unit} {I G : RV → Prop} {F : RV → RV}
    (h : RegExact L w P I G F) (p q : HeadPos k w.length) (hi : I (A p)) :
    HeadExec w P p () q ↔ G (A p) ∧ HeadFrame L.heads p q ∧ A q=F (A p) := by
  constructor
  · exact h.1 p q hi
  · rintro ⟨hg,hf,hv⟩
    obtain ⟨u,hu⟩ := h.2 p hi hg
    obtain ⟨_,fu,eu⟩ := h.1 p u hi hu
    have he := layout_unique L hf fu (hv.trans eu.symm)
    subst q
    exact hu

/-- Equivalent guards and output maps on valid numerical states preserve exact execution. -/
theorem rex_change {P : HeadProg k Unit} {I J G G' : RV → Prop}
    {F F' : RV → RV} (h : RegExact L w P I G F)
    (hi : ∀ a, J a → I a) (hg : ∀ a, valid C a → J a → (G a ↔ G' a))
    (hf : ∀ a, valid C a → J a → G' a → F a = F' a) :
    RegExact L w P J G' F' := by
  constructor
  · intro p q hp he
    obtain ⟨g,f,e⟩ := h.1 p q (hi _ hp) he
    have g' : G' (A p) := (hg _ (val_valid L w p) hp).mp g
    exact ⟨g',f,e.trans (hf _ (val_valid L w p) hp g')⟩
  · intro p hp g
    apply h.2 p (hi _ hp)
    exact (hg _ (val_valid L w p) hp).mpr g

/-- Sequential composition conjoins the guards at their respective entries and composes the
  numerical maps. -/
theorem rex_seq {P Q : HeadProg k Unit} {I J G B : RV → Prop}
    {F K : RV → RV} (hp : RegExact L w P I G F) (hq : RegExact L w Q J B K)
    (hI : ∀ a, I a → G a → J (F a)) :
    RegExact L w (headSeq P Q) I (fun a => G a ∧ B (F a)) (fun a => K (F a)) := by
  constructor
  · intro p q hi h
    obtain ⟨u,hu,hv⟩ := (headExec_seq_iff w _ _ p q ()).mp h
    obtain ⟨gu,fu,eu⟩ := hp.1 p u hi hu
    have hj : J (A u) := by
      rw [eu]
      exact hI _ hi gu
    obtain ⟨gv,fv,ev⟩ := hq.1 u q hj hv
    rw [eu] at gv ev
    exact ⟨⟨gu,gv⟩,transfer_frame_trans fu fv,ev⟩
  · rintro p hi ⟨g,b⟩
    obtain ⟨u,hu⟩ := hp.2 p hi g
    have eu : A u = F (A p) := (hp.1 p u hi hu).2.2
    have hj : J (A u) := by
      rw [eu]
      exact hI _ hi g
    have hb : B (A u) := by
      rw [eu]
      exact b
    obtain ⟨q,hq'⟩ := hq.2 u hj hb
    exact ⟨q,HeadExec.bind hu hq'⟩

private theorem rex_one (i : Fin 7) (P : HeadProg k Unit) (I G : RV → Prop) (f : RV → ℕ)
    (h : ∀ (p q : HeadPos k w.length), I (A p) → (HeadExec w P p () q ↔
      G (A p) ∧ HeadFrame (H (L.reg i)) p q ∧ A q i = f (A p)))
    (hb : ∀ (p : HeadPos k w.length), I (A p) → G (A p) → f (A p) < C) :
    RegExact L w P I G (fun a => W a i (f a)) := by
  constructor
  · intro p q hi he
    obtain ⟨hg,hf,hv⟩ := (h p q hi).mp he
    refine ⟨hg,fun j hj => hf j (fun hm => hj ⟨i,hm⟩),?_⟩
    funext j
    by_cases hj : j=i
    · subst j
      change A q i = W (A p) i (f (A p)) i
      rw [write_same]
      exact hv
    · change A q j = (if j=i then f (A p) else A p j)
      rw [ite_eq_right hj]
      exact transfer_other_value (L.apart i j (Ne.symm hj)) hf
  · intro p hi hg
    obtain ⟨q,hf,hv⟩ := uniformRegValue_exists (L.reg i) p (f (A p)) (hb p hi hg)
    exact ⟨q,(h p q hi).mpr ⟨hg,hf,hv⟩⟩

/-- Clearing a register preserves every other numerical register. -/
theorem rex_clear (i : Fin 7) (I : RV → Prop) :
    RegExact L w (uniformClear (L.reg i)) I (fun _ => True) (fun a => W a i 0) := by
  apply rex_one L w
  · intro p q _
    rw [uniformClear_iff]
    exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩
  · intro p _ _
    have h := headRegValue_bound (L.reg i) p
    omega

/-- Increment is exact precisely when the incremented value fits the radix capacity. -/
theorem rex_inc (i : Fin 7) (I : RV → Prop) :
    RegExact L w (uniformShift true (L.reg i)) I (fun a => a i+1<C)
      (fun a => W a i (a i+1)) := by
  apply rex_one L w
  · intro p q _
    rw [uniformShift_iff]
    change (HeadFrame (H (L.reg i)) p q ∧ (A q i:ℤ)=(A p i:ℤ)+1) ↔ _
    have h : A q i<C := val_valid L w q i
    constructor
    · rintro ⟨hf,hv⟩
      exact ⟨by omega,hf,by omega⟩
    · rintro ⟨_,hf,hv⟩
      exact ⟨hf,by omega⟩
  · intro _ _ h
    exact h

/-- Decrement is exact precisely when the source register is positive. -/
theorem rex_dec (i : Fin 7) (I : RV → Prop) :
    RegExact L w (uniformShift false (L.reg i)) I (fun a => 0<a i)
      (fun a => W a i (a i-1)) := by
  apply rex_one L w
  · intro p q _
    rw [uniformShift_iff]
    change (HeadFrame (H (L.reg i)) p q ∧ (A q i:ℤ)=(A p i:ℤ)+(-1)) ↔ _
    constructor
    · rintro ⟨hf,hv⟩
      exact ⟨by omega,hf,by omega⟩
    · rintro ⟨hg,hf,hv⟩
      exact ⟨hf,by omega⟩
  · intro p _ _
    have h : A p i<C := val_valid L w p i
    change A p i-1<C
    omega

end Contracts

/-- Select copy, addition or subtraction on a fixed disjoint triple (Holzer, Lemma 7). -/
def binary {k d : ℕ} (T : UniformRegTriple k d) : Option Bool → HeadProg k Unit
  | none => uniformCopy T
  | some b => uniformAccumulate T b

/-- The numerical success guard for copy, addition or subtraction. -/
def binGuard (op : Option Bool) (c x y : ℕ) : Prop :=
  match op with
  | none => True
  | some true => y+x<c
  | some false => x≤y

/-- The resulting destination value for copy, addition or subtraction. -/
def binValue (op : Option Bool) (x y : ℕ) : ℕ :=
  match op with
  | none => x
  | some true => y+x
  | some false => y-x

/-- Every selected copy or accumulation program is deterministic. -/
theorem binary_det {k d : ℕ} (T : UniformRegTriple k d) (op : Option Bool) :
    HeadDet (binary T op) := by
  cases op with
  | none => exact uniformCopy_det T
  | some b => exact uniformAccumulate_det T b

private theorem binary_iff {k d : ℕ} (T : UniformRegTriple k d) (op : Option Bool)
    (w : List Bool) (p q : HeadPos k w.length) (hz : V T.z p = 0) :
    HeadExec w (binary T op) p () q ↔
      binGuard op (headCap w.length d) (V T.x p) (V T.y p) ∧
      HeadFrame (H T.y) p q ∧ V T.y q=binValue op (V T.x p) (V T.y p) := by
  have shrink (hf : HeadFrame T.heads p q) (hx : V T.x q=V T.x p)
      (hs : V T.z q=0) : HeadFrame (H T.y) p q := by
    intro j hj
    by_cases h : j∈H T.x
    · obtain ⟨i,rfl⟩ := h
      exact transfer_value_digits T.x hx i
    · by_cases h' : j∈H T.z
      · obtain ⟨i,rfl⟩ := h'
        exact transfer_value_digits T.z (hs.trans hz.symm) i
      · apply hf j
        intro hm
        change j∈H T.x ∨ j∈H T.y ∨ j∈H T.z at hm
        exact hm.elim h (fun hm => hm.elim hj h')
  have grow (hf : HeadFrame (H T.y) p q) :
      HeadFrame T.heads p q ∧ V T.x q=V T.x p ∧ V T.z q=0 :=
    ⟨transfer_frame_right (transfer_frame_left hf),
      transfer_other_value (transfer_apart_symm T.xy) hf,
      (transfer_other_value T.yz hf).trans hz⟩
  cases op with
  | none =>
      rw [binary,uniformCopy_iff T w p q hz]
      constructor
      · rintro ⟨hf,hx,hy,hs⟩
        exact ⟨trivial,shrink hf hx hs,hy⟩
      · rintro ⟨_,hf,hy⟩
        obtain ⟨f,x,s⟩ := grow hf
        exact ⟨f,x,hy,s⟩
  | some b =>
      rw [binary,uniformAccumulate_iff T b w p q hz]
      have hb := headRegValue_bound T.y q
      cases b
      · change (HeadFrame T.heads p q ∧ V T.x q=V T.x p ∧
          (V T.y q:ℤ)=(V T.y p:ℤ)+(-(V T.x p:ℤ)) ∧ V T.z q=0) ↔ _
        constructor
        · rintro ⟨hf,hx,hy,hs⟩
          exact ⟨by change V T.x p≤V T.y p; omega,
            shrink hf hx hs,by change V T.y q=V T.y p-V T.x p; omega⟩
        · rintro ⟨hg,hf,hy⟩
          obtain ⟨f,x,s⟩ := grow hf
          change V T.x p≤V T.y p at hg
          change V T.y q=V T.y p-V T.x p at hy
          exact ⟨f,x,by omega,s⟩
      · change (HeadFrame T.heads p q ∧ V T.x q=V T.x p ∧
          (V T.y q:ℤ)=(V T.y p:ℤ)+(V T.x p:ℤ) ∧ V T.z q=0) ↔ _
        constructor
        · rintro ⟨hf,hx,hy,hs⟩
          exact ⟨by change V T.y p+V T.x p<headCap w.length d; omega,
            shrink hf hx hs,by change V T.y q=V T.y p+V T.x p; omega⟩
        · rintro ⟨_,hf,hy⟩
          obtain ⟨f,x,s⟩ := grow hf
          change V T.y q=V T.y p+V T.x p at hy
          exact ⟨f,x,by omega,s⟩

/-- Select the arithmetic operation on two registers using register four as scratch. -/
def binAt {k d : ℕ} (L : UniformRegLayout k d 7) (op : Option Bool)
    (i j : Fin 7) (hij : i ≠ j) (hi : i ≠ 4) (hj : j ≠ 4) : HeadProg k Unit :=
  binary (L.triple i j 4 hij hi hj) op

section Arithmetic

variable {k d : ℕ} (L : UniformRegLayout k d 7) (w : List Bool)

local notation "A" => L.values
local notation "C" => headCap w.length d

/-- The binary macro has its exact one-register guard and postcondition on zero scratch. -/
theorem rex_bin (op : Option Bool) (i j : Fin 7)
    (hij : i ≠ j) (hi : i ≠ 4) (hj : j ≠ 4) :
    RegExact L w (binAt L op i j hij hi hj) Z
      (fun a => binGuard op C (a i) (a j))
      (fun a => W a j (binValue op (a i) (a j))) := by
  apply rex_one L w
  · intro p q hz
    exact binary_iff (L.triple i j 4 hij hi hj) op w p q hz
  · intro p _ hg
    have hx := val_valid L w p i
    have hy := val_valid L w p j
    cases op with
    | none => exact hx
    | some b =>
        cases b
        · change A p j-A p i<C
          omega
        · exact hg

/-- A strictly decreasing numerical measure, exact body, and stop invariant give the exact guarded
  loop relation. -/
theorem rex_loop {P S : HeadProg k Unit} {I D G B : RV → Prop}
    {F K : RV → RV} (μ : RV → ℕ) (hs : RegExact L w S I B K)
    (hu : ∀ (p q : HeadPos k w.length), I (A p) → (HeadExec w P p () q ↔
      (¬ D (A p) ∧ q = p) ∨ (D (A p) ∧ ∃ u, HeadExec w S p () u ∧ HeadExec w P u () q)))
    (hstop : ∀ a, valid C a → I a → ¬ D a → G a ∧ F a = a)
    (hnext : ∀ a, valid C a → I a → D a →
      (G a ↔ B a ∧ G (K a)) ∧ (B a → I (K a)) ∧
      (B a → μ (K a) < μ a) ∧ (G a → F (K a) = F a)) :
    RegExact L w P I G F := by
  have aux : ∀ n (p : HeadPos k w.length), μ (A p)=n → I (A p) →
      (∀ q, HeadExec w P p () q →
        G (A p) ∧ HeadFrame L.heads p q ∧ A q=F (A p)) ∧
      (G (A p) → ∃ q, HeadExec w P p () q) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro p hn hi
      by_cases hd : D (A p)
      · obtain ⟨hg,hI,hm,hF⟩ := hnext _ (val_valid L w p) hi hd
        constructor
        · intro q hq
          rcases (hu p q hi).mp hq with ⟨hn',_⟩ | ⟨_,u,he,hr⟩
          · exact (hn' hd).elim
          · obtain ⟨hb,hf,hv⟩ := hs.1 p u hi he
            have hlt : μ (A u)<n := by
              rw [hv,← hn]
              exact hm hb
            have hI' : I (A u) := by
              rw [hv]
              exact hI hb
            obtain ⟨g,f,e⟩ := (ih _ hlt u rfl hI').1 q hr
            rw [hv] at g e
            have hh := hg.mpr ⟨hb,g⟩
            exact ⟨hh,transfer_frame_trans hf f,e.trans (hF hh)⟩
        · intro h
          obtain ⟨hb,g⟩ := hg.mp h
          obtain ⟨u,he⟩ := hs.2 p hi hb
          have hv := (hs.1 p u hi he).2.2
          have hlt : μ (A u)<n := by
            rw [hv,← hn]
            exact hm hb
          have hI' : I (A u) := by
            rw [hv]
            exact hI hb
          obtain ⟨q,hq⟩ := (ih _ hlt u rfl hI').2 (by rw [hv]; exact g)
          exact ⟨q,(hu p q hi).mpr (Or.inr ⟨hd,u,he,hq⟩)⟩
      · obtain ⟨hg,hf⟩ := hstop _ (val_valid L w p) hi hd
        constructor
        · intro q hq
          rcases (hu p q hi).mp hq with ⟨_,he⟩ | ⟨h,_⟩
          · subst q
            exact ⟨hg,transfer_frame_refl _ _,hf.symm⟩
          · exact (hd h).elim
        · intro _
          exact ⟨p,(hu p p hi).mpr (Or.inl ⟨hd,rfl⟩)⟩
  exact ⟨fun p q hi => (aux _ p rfl hi).1 q,
    fun p hi => (aux _ p rfl hi).2⟩

/-- The counted loop either stops at zero or executes its decrement and body once. -/
theorem repeat_unroll (i : Fin 7) (P : HeadProg k Unit)
    (p q : HeadPos k w.length) :
    HeadExec w (uniformRepeat (L.reg i) P) p () q ↔
      (¬ 0<A p i ∧ q=p) ∨
      (0<A p i ∧ ∃ u,
        HeadExec w (headSeq (uniformShift false (L.reg i)) P) p () u ∧
        HeadExec w (uniformRepeat (L.reg i) P) u () q) := by
  rw [uniformRepeat_unroll]
  by_cases hz : A p i=0
  · have hn : ¬ 0<A p i := by omega
    rw [ite_eq_left (show V (L.reg i) p=0 from hz)]
    simp [hn]
  · have hp : 0<A p i := by omega
    rw [ite_eq_right (show V (L.reg i) p≠0 from hz)]
    simp [hp]

/-- Increment a register a prescribed finite number of times. -/
def incConst (R : HeadReg k d) : ℕ → HeadProg k Unit
  | 0 => .ret ()
  | j+1 => headSeq (uniformShift true R) (incConst R j)

/-- Load a fixed natural by clearing and then incrementing the same register. -/
def setConst (R : HeadReg k d) (b : ℕ) : HeadProg k Unit :=
  headSeq (uniformClear R) (incConst R b)

private theorem incConst_det (R : HeadReg k d) (b : ℕ) :
    HeadDet (incConst R b) := by
  induction b with
  | zero => exact HeadDet.ret ()
  | succ b ih => exact headSeq_det (uniformShift_det true R) ih

/-- Loading a fixed constant is deterministic. -/
theorem setConst_det (R : HeadReg k d) (b : ℕ) :
    HeadDet (setConst R b) :=
  headSeq_det (uniformClear_det R) (incConst_det R b)

private theorem rex_incConst (i : Fin 7) (b : ℕ) :
    RegExact L w (incConst (L.reg i) b) (fun _ => True)
      (fun a => a i+b<C) (fun a => W a i (a i+b)) := by
  induction b with
  | zero =>
      constructor
      · intro p q _ h
        obtain ⟨_,hq⟩ := (headExec_ret_iff w () () p q).mp h
        subst q
        refine ⟨by change A p i<C; exact val_valid L w p i,
          transfer_frame_refl _ _,?_⟩
        funext j
        by_cases hj : j=i
        · subst j
          change A p i = W (A p) i (A p i) i
          exact (write_same (A p) i (A p i)).symm
        · change A p j = (if j=i then A p i else A p j)
          rw [ite_eq_right hj]
      · intro p _ _
        exact ⟨p,HeadExec.ret () p⟩
  | succ b ih =>
      change RegExact L w
        (headSeq (uniformShift true (L.reg i)) (incConst (L.reg i) b)) _ _ _
      apply rex_change L w
        (rex_seq L w (rex_inc L w i (fun _ => True)) ih (fun _ _ _ => trivial))
      · exact fun _ h => h
      · intro a _ _
        rw [write_same]
        omega
      · intro a _ _ _
        change W (W a i (a i+1)) i ((W a i (a i+1)) i+b)=W a i (a i+(b+1))
        rw [write_same,write_twice,show a i+1+b=a i+(b+1) by omega]

/-- Loading a fixed constant is exact precisely when it fits the capacity. -/
theorem rex_const (i : Fin 7) (b : ℕ) (I : RV → Prop) :
    RegExact L w (setConst (L.reg i) b) I (fun _ => b<C)
      (fun a => W a i b) := by
  apply rex_change L w
    (rex_seq L w (rex_clear L w i I) (rex_incConst L w i b)
      (fun _ _ _ => trivial))
  · exact fun _ h => h
  · intro a _ _
    rw [write_same,Nat.zero_add]
    simp
  · intro a _ _ _
    change W (W a i 0) i ((W a i 0) i+b)=W a i b
    rw [write_same,write_twice,Nat.zero_add]

/-- Consume the copied multiplier and accumulate the multiplicand into the destination. -/
def mulLoop : HeadProg k Unit :=
  uniformRepeat (L.reg 3)
    (binAt L (some true) 1 2 (by decide) (by decide) (by decide))

/-- The counted multiply-accumulate loop is deterministic. -/
theorem mulLoop_det : HeadDet (mulLoop L) :=
  uniformRepeat_det _ (binary_det _ (some true))

/-- The multiply-accumulate invariant gives the exact capacity guard and consumes the copied
  multiplier. -/
theorem rex_mulLoop :
    RegExact L w (mulLoop L) Z (fun a => a 2+a 3*a 1<C)
      (fun a => W (W a 3 0) 2 (a 2+a 3*a 1)) := by
  have hs := rex_seq L w (rex_dec L w 3 Z)
    (rex_bin L w (some true) 1 2 (by decide) (by decide) (by decide))
    (fun _ h _ => h)
  apply rex_loop L w (D := fun a => 0<a 3) (μ := fun a => a 3) hs
  · intro p q _
    exact repeat_unroll L w 3 _ p q
  · intro a hv _ hn
    have h : a 3=0 := by omega
    refine ⟨by rw [h,Nat.zero_mul,Nat.add_zero]; exact hv 2,?_⟩
    funext j
    fin_cases j
    · rfl
    · rfl
    · change a 2+a 3*a 1=a 2
      rw [h,Nat.zero_mul,Nat.add_zero]
    · exact h.symm
    · rfl
    · rfl
    · rfl
  · intro a _ hi hp
    have he : a 3*a 1=(a 3-1)*a 1+a 1 := by
      calc
        a 3*a 1=((a 3-1)+1)*a 1 := by
          rw [Nat.sub_add_cancel (by omega : 1≤a 3)]
        _=(a 3-1)*a 1+a 1 := by ring
    refine ⟨?_,fun _ => hi,fun _ => ?_,fun _ => ?_⟩
    · change (a 2+a 3*a 1<C) ↔
        (0<a 3 ∧ a 2+a 1<C) ∧ a 2+a 1+(a 3-1)*a 1<C
      omega
    · change a 3-1<a 3
      omega
    · funext j
      fin_cases j
      · rfl
      · rfl
      · change a 2+a 1+(a 3-1)*a 1=a 2+a 3*a 1
        rw [he]; ac_rfl
      · rfl
      · rfl
      · rfl
      · rfl

/-- Accumulate registers zero times one into two; three is the consumed
copy, four zero scratch. Preserve all other registers (Holzer, Lemma 7). -/
def uniformMul : HeadProg k Unit :=
  headSeq (binAt L none 0 3 (by decide) (by decide) (by decide)) (mulLoop L)

/-- Product is deterministic even off the guarded domain (Lemma 7). -/
theorem uniformMul_det : HeadDet (uniformMul L) :=
  headSeq_det (binary_det _ none) (mulLoop_det L)

private theorem rex_mul :
    RegExact L w (uniformMul L) Z (fun a => a 2+a 0*a 1<C)
      (fun a => W (W a 3 0) 2 (a 2+a 0*a 1)) := by
  apply rex_change L w
    (rex_seq L w (rex_bin L w none 0 3 (by decide) (by decide) (by decide))
      (rex_mulLoop L w) (fun _ h _ => h))
  · exact fun _ h => h
  · intro a _ _
    change (True ∧ a 2+a 0*a 1<C) ↔ a 2+a 0*a 1<C
    simp
  · intro a _ _ _
    funext j
    fin_cases j <;> rfl

/-- Exact guarded multiply-accumulate; overflow has no successful execution
on a zero-scratch entry (Holzer, Lemma 7). -/
theorem uniformMul_iff (p q : HeadPos k w.length) (hz : A p 4 = 0) :
    HeadExec w (uniformMul L) p () q ↔
      A p 2+A p 0*A p 1<C ∧ HeadFrame L.heads p q ∧
      A q=W (W (A p) 3 0) 2 (A p 2+A p 0*A p 1) :=
  rex_iff L w (rex_mul L w) p q hz

end Arithmetic
end Agafonov.Holzer
