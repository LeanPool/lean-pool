/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegProduct
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-! # Guarded division, power and logarithm
Holzer (2002), Lemma 7. The shared exact register contracts account for
all guard failures as well as the successful framed endpoints. -/

@[expose] public section

namespace Agafonov.Holzer
local notation "V" => headRegValue
local notation "W" => uniformRegWrite
local notation "Z" => zeroTemp
section Arithmetic
variable {k d : ℕ} (L : UniformRegLayout k d 7) (w : List Bool)
local notation "A" => L.values
local notation "C" => headCap w.length d
/-- Head program testing whether the first register is at least the second. -/
def geTest (T : UniformRegTriple k d) : HeadProg k Bool :=
  headBind (uniformCompare T) (fun o => .ret (decide (o≠.less)))
private theorem geTest_det (T : UniformRegTriple k d) : HeadDet (geTest T) :=
  HeadDet.bind (uniformCompare_det T) (fun _ => HeadDet.ret _)
private theorem pure_bind {σ ρ : Type} [Fintype σ] (P : HeadProg k σ)
    (f : σ → HeadProg k ρ) (p q : HeadPos k w.length) (b : σ) (r : ρ)
    (h : ∀ s u, HeadExec w P p s u ↔ s = b ∧ u = p) :
    HeadExec w (headBind P f) p r q ↔ HeadExec w (f b) p r q := by
  rw [headExec_bind_iff]
  constructor
  · rintro ⟨s,u,hs,hr⟩
    obtain ⟨rfl,rfl⟩ := (h s u).mp hs
    exact hr
  · intro hr
    exact ⟨b,p,(h b p).mpr ⟨rfl,rfl⟩,hr⟩
private theorem geTest_iff (T : UniformRegTriple k d)
    (p q : HeadPos k w.length) (b : Bool) (hz : V T.z p = 0) :
    HeadExec w (geTest T) p b q ↔ b=decide (V T.y p≤V T.x p) ∧ q=p := by
  unfold geTest
  rw [pure_bind w _ _ p q _ b
    (fun s u => uniformCompare_iff T w p u s hz),headExec_ret_iff]
  have hbool : decide (uniformOrder (V T.x p) (V T.y p) ≠ UniformRegOrder.less) =
      decide (V T.y p≤V T.x p) := by
    by_cases hlt : V T.x p<V T.y p
    · have hnot : ¬ V T.y p≤V T.x p := by omega
      rw [uniformOrder,ite_eq_left hlt,decide_eq_false hnot]; rfl
    · have hle : V T.y p≤V T.x p := by omega
      rw [uniformOrder,ite_eq_right hlt]
      by_cases heq : V T.x p=V T.y p
      · rw [ite_eq_left heq,decide_eq_true hle]; rfl
      · rw [ite_eq_right heq,decide_eq_true hle]; rfl
  rw [hbool]
/-- Run an iteration when the loop test returns true. -/
def whileBody (test : HeadProg k Bool) (body : HeadProg k Unit)
    (_ : Unit) : HeadProg k (Unit⊕Unit) :=
  headBind test (fun b => if b then headSeq body (.ret (.inl ())) else .ret (.inr ()))
/-- Head program repeatedly running a body while its test returns true. -/
def whileProg (test : HeadProg k Bool) (body : HeadProg k Unit) : HeadProg k Unit :=
  .loop (inferInstance : Fintype Unit) (whileBody test body) ()
private theorem while_det {test : HeadProg k Bool} {body : HeadProg k Unit}
    (ht : HeadDet test) (hb : HeadDet body) : HeadDet (whileProg test body) := by
  unfold whileProg
  apply HeadDet.loop
  intro _
  unfold whileBody
  apply HeadDet.bind ht
  intro b
  cases b
  · exact HeadDet.ret _
  · exact headSeq_det hb (HeadDet.ret _)
private theorem loop_unroll {σ ρ : Type} (F : Fintype σ)
    (body : σ → HeadProg k (σ ⊕ ρ)) (s : σ)
    (p q : HeadPos k w.length) (r : ρ) :
    HeadExec w (.loop F body s) p r q ↔
      HeadExec w (body s) p (.inr r) q ∨
      ∃ t u, HeadExec w (body s) p (.inl t) u ∧
        HeadExec w (.loop F body t) u r q := by
  constructor
  · intro h
    cases h with
    | loopDone hb => exact Or.inl hb
    | loopAgain hb hr => exact Or.inr ⟨_,_,hb,hr⟩
  · rintro (h | ⟨t,u,hb,hr⟩)
    · exact HeadExec.loopDone h
    · exact HeadExec.loopAgain hb hr
private theorem while_unroll (test : HeadProg k Bool) (body : HeadProg k Unit)
    (p q : HeadPos k w.length) (D : Prop) [Decidable D]
    (ht : ∀ b u, HeadExec w test p b u ↔ b = decide D ∧ u = p) :
    HeadExec w (whileProg test body) p () q ↔
      (¬ D ∧ q=p) ∨
      (D ∧ ∃ u, HeadExec w body p () u ∧ HeadExec w (whileProg test body) u () q) := by
  have hbody (s : Unit⊕Unit) (u : HeadPos k w.length) :
      HeadExec w (whileBody test body ()) p s u ↔
        (¬ D ∧ s=.inr () ∧ u=p) ∨
        (D ∧ s=.inl () ∧ HeadExec w body p () u) := by
    unfold whileBody
    rw [pure_bind w _ _ p u _ s ht]
    by_cases hd : D
    · rw [ite_eq_left (decide_eq_true hd),headExec_seq_iff]
      constructor
      · rintro ⟨v,hv,hr⟩
        obtain ⟨hs,hu⟩ := (headExec_ret_iff w (Sum.inl () : Unit⊕Unit) s v u).mp hr
        subst s
        subst u
        exact Or.inr ⟨hd,rfl,hv⟩
      · rintro (⟨hn,_,_⟩ | ⟨_,hs,h⟩)
        · exact (hn hd).elim
        · subst s
          exact ⟨u,h,HeadExec.ret (Sum.inl () : Unit⊕Unit) u⟩
    · rw [ite_eq_right (by simp [hd]),headExec_ret_iff]
      simp [hd]
  rw [whileProg,loop_unroll]
  constructor
  · rintro (h | ⟨t,u,h,hr⟩)
    · rcases (hbody _ q).mp h with ⟨hn,_,he⟩ | ⟨_,he,_⟩
      · exact Or.inl ⟨hn,he⟩
      · cases he
    · cases t
      rcases (hbody _ u).mp h with ⟨_,he,_⟩ | ⟨hd,_,hb⟩
      · cases he
      · exact Or.inr ⟨hd,u,hb,hr⟩
  · rintro (⟨hn,he⟩ | ⟨hd,u,hb,hr⟩)
    · subst q
      exact Or.inl ((hbody (Sum.inr ()) p).mpr (Or.inl ⟨hn,rfl,rfl⟩))
    · exact Or.inr ⟨(),u,(hbody (Sum.inl ()) u).mpr (Or.inr ⟨hd,rfl,hb⟩),hr⟩
/-- Whether a nonzero divisor fits in the current remainder. -/
def divTest : HeadProg k Bool :=
  headBind (uniformZero (L.reg 1)) (fun b =>
    if b then .ret false
    else geTest (L.triple 3 1 4 (by decide) (by decide) (by decide)))
private theorem divTest_det : HeadDet (divTest L) := by
  unfold divTest
  apply HeadDet.bind (uniformZero_det _)
  intro b
  cases b
  · exact geTest_det _
  · exact HeadDet.ret _
private theorem divTest_iff (p q : HeadPos k w.length) (b : Bool) (hz : Z (A p)) :
    HeadExec w (divTest L) p b q ↔
      b=decide (0<A p 1 ∧ A p 1≤A p 3) ∧ q=p := by
  unfold divTest
  rw [pure_bind w _ _ p q (decide (A p 1=0)) b
    (fun s u => (uniformZero_iff (L.reg 1) w p u s).trans (and_comm))]
  by_cases h : A p 1=0
  · rw [ite_eq_left (decide_eq_true h),headExec_ret_iff]
    simp [h]
  · rw [ite_eq_right (by simp [h]),geTest_iff w
      (L.triple 3 1 4 (by decide) (by decide) (by decide)) p q b hz]
    have hp : 0<A p 1 := by omega
    change (b=decide (A p 1≤A p 3) ∧ q=p) ↔ _
    simp [hp]
/-- One subtraction of the divisor and increment of the quotient. -/
def divStep : HeadProg k Unit :=
  headSeq (binAt L (some false) 1 3 (by decide) (by decide) (by decide))
    (uniformShift true (L.reg 2))
/-- Repeated subtraction loop for natural-number division. -/
def divLoop : HeadProg k Unit := whileProg (divTest L) (divStep L)
private theorem divLoop_det : HeadDet (divLoop L) :=
  while_det (divTest_det L)
    (headSeq_det (binary_det _ (some false)) (uniformShift_det true _))
private theorem rex_divLoop :
    RegExact L w (divLoop L) Z (fun a => a 2+a 3/a 1<C)
      (fun a => W (W a 3 (a 3%a 1)) 2 (a 2+a 3/a 1)) := by
  have hs := rex_seq L w
    (rex_bin L w (some false) 1 3 (by decide) (by decide) (by decide))
    (rex_inc L w 2 Z) (fun _ h _ => h)
  apply rex_loop L w (D := fun a => 0<a 1 ∧ a 1≤a 3)
    (μ := fun a => a 3) hs
  · intro p q hz
    exact while_unroll w _ _ p q _ (fun b u => divTest_iff L w p u b hz)
  · intro a hv _ hn
    have he : a 3/a 1=0 ∧ a 3%a 1=a 3 := by
      by_cases h : a 1=0
      · simp [h]
      · have hl : a 3<a 1 := by omega
        exact ⟨Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl⟩
    refine ⟨by rw [he.1,Nat.add_zero]; exact hv 2,?_⟩
    funext j
    fin_cases j
    · rfl
    · rfl
    · change a 2+a 3/a 1=a 2
      rw [he.1,Nat.add_zero]
    · exact he.2
    · rfl
    · rfl
    · rfl
  · intro a _ hi hd
    have hdiv : a 3/a 1=(a 3-a 1)/a 1+1 := Nat.div_eq_sub_div hd.1 hd.2
    have hmod : a 3%a 1=(a 3-a 1)%a 1 := Nat.mod_eq_sub_mod hd.2
    refine ⟨?_,fun _ => hi,fun _ => ?_,fun _ => ?_⟩
    · change (a 2+a 3/a 1<C) ↔
        (a 1≤a 3 ∧ a 2+1<C) ∧ a 2+1+(a 3-a 1)/a 1<C
      have linear (x t c : ℕ) :
          x+(t+1)<c ↔ x+1<c ∧ x+1+t<c := by
        omega
      rw [hdiv]
      constructor
      · intro hg
        obtain ⟨hfirst,hrest⟩ := (linear (a 2) ((a 3-a 1)/a 1) C).mp hg
        exact ⟨⟨hd.2,hfirst⟩,hrest⟩
      · rintro ⟨⟨_,hfirst⟩,hrest⟩
        exact (linear (a 2) ((a 3-a 1)/a 1) C).mpr ⟨hfirst,hrest⟩
    · change a 3-a 1<a 3
      omega
    · funext j
      fin_cases j
      · rfl
      · rfl
      · change a 2+1+(a 3-a 1)/a 1=a 2+a 3/a 1
        rw [hdiv]; ac_rfl
      · change (a 3-a 1)%a 1=a 3%a 1
        exact hmod.symm
      · rfl
      · rfl
      · rfl
/-- Preserve numerator zero and divisor one; quotient two, remainder three.
A zero divisor returns zero quotient and original numerator remainder. -/
def uniformDivMod : HeadProg k Unit :=
  headSeq (headSeq (uniformClear (L.reg 2))
    (binAt L none 0 3 (by decide) (by decide) (by decide))) (divLoop L)
/-- Division is deterministic (Holzer, Lemma 7). -/
theorem uniformDivMod_det : HeadDet (uniformDivMod L) :=
  headSeq_det (headSeq_det (uniformClear_det _) (binary_det _ none)) (divLoop_det L)
private theorem rex_div :
    RegExact L w (uniformDivMod L) Z (fun _ => True)
      (fun a => W (W a 3 (a 0%a 1)) 2 (a 0/a 1)) := by
  have h := rex_seq L w
    (rex_seq L w (rex_clear L w 2 Z)
      (rex_bin L w none 0 3 (by decide) (by decide) (by decide))
      (fun _ z _ => z))
    (rex_divLoop L w) (fun _ z _ => z)
  apply rex_change L w h
  · exact fun _ h => h
  · intro a hv _
    change ((True ∧ True) ∧ 0+a 0/a 1<C) ↔ True
    have hb := (Nat.div_le_self (a 0) (a 1)).trans_lt (hv 0)
    simp [hb]
  · intro a _ _ _
    funext j
    fin_cases j
    · rfl
    · rfl
    · change 0+a 0/a 1=a 0/a 1
      exact Nat.zero_add _
    · rfl
    · rfl
    · rfl
    · rfl
/-- Exact quotient and remainder, including zero divisor (Lemma 7).
The quotient is bounded by the numerator, so no further guard is necessary. -/
theorem uniformDivMod_iff (p q : HeadPos k w.length) (hz : A p 4 = 0) :
    HeadExec w (uniformDivMod L) p () q ↔
      HeadFrame L.heads p q ∧
      A q=W (W (A p) 3 (A p 0%A p 1)) 2 (A p 0/A p 1) := by
  rw [rex_iff L w (rex_div L w) p q hz]
  simp
/-- One multiplication step in the repeated-power computation. -/
def powBody : HeadProg k Unit :=
  headSeq (binAt L none 2 3 (by decide) (by decide) (by decide))
    (headSeq (uniformClear (L.reg 2)) (mulLoop L))
private theorem powBody_det : HeadDet (powBody L) :=
  headSeq_det (binary_det _ none)
    (headSeq_det (uniformClear_det _) (mulLoop_det L))
private theorem rex_powBody :
    RegExact L w (powBody L) Z (fun a => a 2*a 1<C)
      (fun a => W (W a 3 0) 2 (a 2*a 1)) := by
  have h := rex_seq L w
    (rex_bin L w none 2 3 (by decide) (by decide) (by decide))
    (rex_seq L w (rex_clear L w 2 Z) (rex_mulLoop L w) (fun _ z _ => z))
    (fun _ z _ => z)
  apply rex_change L w h
  · exact fun _ h => h
  · intro a _ _
    change (True ∧ True ∧ 0+a 2*a 1<C) ↔ a 2*a 1<C
    simp
  · intro a _ _ _
    funext j
    fin_cases j
    · rfl
    · rfl
    · change 0+a 2*a 1=a 2*a 1
      exact Nat.zero_add _
    · rfl
    · rfl
    · rfl
    · rfl
/-- Compute repeated powers using the exponent counter register. -/
def powLoop : HeadProg k Unit := uniformRepeat (L.reg 5) (powBody L)
private theorem powLoop_det : HeadDet (powLoop L) :=
  uniformRepeat_det _ (powBody_det L)
private theorem rex_powLoop :
    RegExact L w (powLoop L) Z (fun a => ∀ j≤a 5, a 2*a 1^j<C)
      (fun a => W (W (W a 5 0) 3 (if a 5=0 then a 3 else 0))
        2 (a 2*a 1^(a 5))) := by
  have hs := rex_seq L w (rex_dec L w 5 Z) (rex_powBody L w) (fun _ h _ => h)
  apply rex_loop L w (D := fun a => 0<a 5) (μ := fun a => a 5) hs
  · intro p q _
    exact repeat_unroll L w 5 _ p q
  · intro a hv _ hn
    have h : a 5=0 := by omega
    refine ⟨?_,?_⟩
    · intro j hj
      have he : j=0 := by omega
      subst j
      rw [pow_zero,Nat.mul_one]
      exact hv 2
    · funext j
      fin_cases j
      · rfl
      · rfl
      · change a 2*a 1^(a 5)=a 2
        rw [h,pow_zero,Nat.mul_one]
      · change (if a 5=0 then a 3 else 0)=a 3
        rw [ite_eq_left h]
      · rfl
      · exact h.symm
      · rfl
  · intro a hv hi hp
    have hpow (j : ℕ) : a 2*a 1^(j+1)=(a 2*a 1)*a 1^j := by
      rw [pow_succ]
      ring
    refine ⟨?_,fun _ => hi,fun _ => ?_,fun _ => ?_⟩
    · change (∀ j≤a 5, a 2*a 1^j<C) ↔
        (0<a 5 ∧ a 2*a 1<C) ∧
          ∀ j≤a 5-1, (a 2*a 1)*a 1^j<C
      constructor
      · intro h
        refine ⟨⟨hp,?_⟩,?_⟩
        · have hh := h 1 (by omega)
          rw [pow_one] at hh
          exact hh
        · intro j hj
          rw [← hpow j]
          exact h (j+1) (by omega)
      · rintro ⟨_,h⟩ j hj
        cases j with
        | zero =>
            rw [pow_zero,Nat.mul_one]
            exact hv 2
        | succ j =>
          rw [hpow j]
          exact h j (by omega)
    · change a 5-1<a 5
      omega
    · have he := hpow (a 5-1)
      rw [Nat.sub_add_cancel (by omega : 1≤a 5)] at he
      have hn : a 5≠0 := by omega
      funext j
      fin_cases j
      · rfl
      · rfl
      · change (a 2*a 1)*a 1^(a 5-1)=a 2*a 1^(a 5)
        exact he.symm
      · change (if a 5-1=0 then 0 else 0)=(if a 5=0 then a 3 else 0)
        rw [ite_eq_right hn]
        split <;> rfl
      · rfl
      · rfl
      · rfl
/-- Power with fixed base b and exponent in zero. Register two is the result,
one holds b, and three and five are cleared (Holzer, Lemma 7). -/
def uniformPower (b : ℕ) : HeadProg k Unit :=
  headSeq (headSeq (headSeq (headSeq (setConst (L.reg 1) b)
    (setConst (L.reg 2) 1)) (uniformClear (L.reg 3)))
    (binAt L none 0 5 (by decide) (by decide) (by decide))) (powLoop L)
/-- All exponent-loop branches are deterministic (Lemma 7). -/
theorem uniformPower_det (b : ℕ) : HeadDet (uniformPower L b) :=
  headSeq_det
    (headSeq_det
      (headSeq_det
        (headSeq_det (setConst_det _ b) (setConst_det _ 1))
        (uniformClear_det _))
      (binary_det _ none))
    (powLoop_det L)
private theorem rex_power (b : ℕ) :
    RegExact L w (uniformPower L b) Z
      (fun a => b<C ∧ 1<C ∧ ∀ j≤a 0, b^j<C)
      (fun a => W (W (W (W a 1 b) 5 0) 3 0) 2 (b^(a 0))) := by
  have h := rex_seq L w
    (rex_seq L w
      (rex_seq L w
        (rex_seq L w (rex_const L w 1 b Z) (rex_const L w 2 1 Z)
          (fun _ z _ => z))
        (rex_clear L w 3 Z) (fun _ z _ => z))
      (rex_bin L w none 0 5 (by decide) (by decide) (by decide))
      (fun _ z _ => z))
    (rex_powLoop L w) (fun _ z _ => z)
  apply rex_change L w h
  · exact fun _ h => h
  · intro a _ _
    change ((((b<C ∧ 1<C) ∧ True) ∧ True) ∧
      ∀ j≤a 0, 1*b^j<C) ↔
      (b<C ∧ 1<C ∧ ∀ j≤a 0, b^j<C)
    simp [and_assoc]
  · intro a _ _ _
    funext j
    fin_cases j
    · rfl
    · rfl
    · change 1*b^(a 0)=b^(a 0)
      exact Nat.one_mul _
    · change (if a 0=0 then 0 else 0)=0
      split <;> rfl
    · rfl
    · rfl
    · rfl
/-- Exact power, guarded by the represented constant and every intermediate
power including the initial one; the exponent is preserved (Lemma 7). -/
theorem uniformPower_iff (b : ℕ) (p q : HeadPos k w.length) (hz : A p 4 = 0) :
    HeadExec w (uniformPower L b) p () q ↔
      (b<C ∧ 1<C ∧ ∀ j≤A p 0, b^j<C) ∧ HeadFrame L.heads p q ∧
      A q=W (W (W (W (A p) 1 b) 5 0) 3 0) 2 (b^(A p 0)) :=
  rex_iff L w (rex_power L w b) p q hz
private def logInv (a : RV) : Prop := Z a ∧ a 1=2 ∧ a 2=0 ∧ a 3=0
/-- One iteration of the logarithm computation. -/
def logStep : HeadProg k Unit :=
  headSeq
    (headSeq
      (headSeq
        (headSeq
          (headSeq
            (headSeq (uniformClear (L.reg 2))
              (binAt L none 5 3 (by decide) (by decide) (by decide)))
            (divLoop L))
          (binAt L none 2 5 (by decide) (by decide) (by decide)))
        (uniformClear (L.reg 2)))
      (uniformClear (L.reg 3)))
    (uniformShift true (L.reg 6))
private theorem logStep_det : HeadDet (logStep L) :=
  headSeq_det
    (headSeq_det
      (headSeq_det
        (headSeq_det
          (headSeq_det
            (headSeq_det (uniformClear_det _) (binary_det _ none))
            (divLoop_det L))
          (binary_det _ none))
        (uniformClear_det _))
      (uniformClear_det _))
    (uniformShift_det true _)
private theorem rex_logStep :
    RegExact L w (logStep L) logInv (fun a => a 6+1<C)
      (fun a => W (W a 5 (a 5/2)) 6 (a 6+1)) := by
  have h := rex_seq L w
    (rex_seq L w
      (rex_seq L w
        (rex_seq L w
          (rex_seq L w
            (rex_seq L w
              (rex_clear L w 2 Z)
              (rex_bin L w none 5 3 (by decide) (by decide) (by decide))
              (fun _ z _ => z))
            (rex_divLoop L w) (fun _ z _ => z))
          (rex_bin L w none 2 5 (by decide) (by decide) (by decide))
          (fun _ z _ => z))
        (rex_clear L w 2 Z) (fun _ z _ => z))
      (rex_clear L w 3 Z) (fun _ z _ => z))
    (rex_inc L w 6 Z) (fun _ z _ => z)
  apply rex_change L w h
  · exact fun _ h => h.1
  · intro a hv _
    change ((((((True ∧ True) ∧ 0+a 5/a 1<C) ∧ True) ∧ True) ∧ True) ∧
      a 6+1<C) ↔ a 6+1<C
    have hb := (Nat.div_le_self (a 5) (a 1)).trans_lt (hv 5)
    simp [hb]
  · intro a _ hi _
    obtain ⟨_,hy,hq,hr⟩ := hi
    funext j
    fin_cases j
    · rfl
    · rfl
    · exact hq.symm
    · exact hr.symm
    · rfl
    · change 0+a 5/a 1=a 5/2
      rw [Nat.zero_add,hy]
    · rfl
/-- Repeat the logarithm step while the next threshold fits. -/
def logLoop : HeadProg k Unit :=
  whileProg (geTest (L.triple 5 1 4 (by decide) (by decide) (by decide))) (logStep L)
private theorem logLoop_det : HeadDet (logLoop L) :=
  while_det (geTest_det _) (logStep_det L)
private theorem rex_logLoop :
    RegExact L w (logLoop L) logInv
      (fun a => a 6+Nat.log2 (a 5)<C)
      (fun a => W (W a 5 (if a 5=0 then 0 else 1))
        6 (a 6+Nat.log2 (a 5))) := by
  apply rex_loop L w (D := fun a => 2≤a 5) (μ := fun a => a 5)
    (rex_logStep L w)
  · intro p q hi
    apply while_unroll w _ _ p q _
    intro b u
    have h := geTest_iff w
      (L.triple 5 1 4 (by decide) (by decide) (by decide)) p u b hi.1
    change (HeadExec w
      (geTest (L.triple 5 1 4 (by decide) (by decide) (by decide))) p b u ↔
      b=decide (A p 1≤A p 5) ∧ u=p) at h
    rw [hi.2.1] at h
    exact h
  · intro a hv _ hn
    have hl : Nat.log2 (a 5)=0 := by
      rw [Nat.log2_def,ite_eq_right hn]
    have he : (if a 5=0 then 0 else 1)=a 5 := by
      split <;> omega
    refine ⟨by rw [hl,Nat.add_zero]; exact hv 6,?_⟩
    funext j
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact he
    · change a 6+Nat.log2 (a 5)=a 6
      rw [hl,Nat.add_zero]
  · intro a _ hi hd
    have hl : Nat.log2 (a 5)=Nat.log2 (a 5/2)+1 := by
      rw [Nat.log2_def,ite_eq_left hd]
    have hp : a 5/2≠0 := by omega
    have hn : a 5≠0 := by omega
    refine ⟨?_,fun _ => hi,fun _ => ?_,fun _ => ?_⟩
    · change (a 6+Nat.log2 (a 5)<C) ↔
        a 6+1<C ∧ a 6+1+Nat.log2 (a 5/2)<C
      omega
    · change a 5/2<a 5
      omega
    · funext j
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · change (if a 5/2=0 then 0 else 1)=(if a 5=0 then 0 else 1)
        rw [ite_eq_right hp,ite_eq_right hn]
      · change a 6+1+Nat.log2 (a 5/2)=a 6+Nat.log2 (a 5)
        rw [hl]; ac_rfl
/-- Floor binary logarithm of zero, returning count in six. One holds two,
two and three are zero, and five holds the last halved value (zero or one).
Holzer, Lemma 7. -/
def uniformLog : HeadProg k Unit :=
  headSeq
    (headSeq
      (headSeq
        (headSeq
          (headSeq (setConst (L.reg 1) 2)
            (uniformClear (L.reg 2)))
          (uniformClear (L.reg 3)))
        (uniformClear (L.reg 6)))
      (binAt L none 0 5 (by decide) (by decide) (by decide)))
    (logLoop L)
/-- Binary logarithm is deterministic (Holzer, Lemma 7). -/
theorem uniformLog_det : HeadDet (uniformLog L) :=
  headSeq_det
    (headSeq_det
      (headSeq_det
        (headSeq_det
          (headSeq_det (setConst_det _ 2) (uniformClear_det _))
          (uniformClear_det _))
        (uniformClear_det _))
      (binary_det _ none))
    (logLoop_det L)
private theorem rex_log :
    RegExact L w (uniformLog L) Z (fun _ => 2<C)
      (fun a => W (W (W (W (W a 1 2) 2 0) 3 0) 5
        (if a 0=0 then 0 else 1)) 6 (Nat.log2 (a 0))) := by
  have h := rex_seq L w
    (rex_seq L w
      (rex_seq L w
        (rex_seq L w
          (rex_seq L w (rex_const L w 1 2 Z) (rex_clear L w 2 Z)
            (fun _ z _ => z))
          (rex_clear L w 3 Z) (fun _ z _ => z))
        (rex_clear L w 6 Z) (fun _ z _ => z))
      (rex_bin L w none 0 5 (by decide) (by decide) (by decide))
      (fun _ z _ => z))
    (rex_logLoop L w) (fun _ z _ => ⟨z,rfl,rfl,rfl⟩)
  apply rex_change L w h
  · exact fun _ h => h
  · intro a hv _
    change (((((2<C ∧ True) ∧ True) ∧ True) ∧ True) ∧
      0+Nat.log2 (a 0)<C) ↔ 2<C
    have hb := (Nat.log2_le_self (a 0)).trans_lt (hv 0)
    simp [hb]
  · intro a _ _ _
    funext j
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change 0+Nat.log2 (a 0)=Nat.log2 (a 0)
      exact Nat.zero_add _
/-- Exact floor binary logarithm (zero maps to zero). Loading two requires
strict room for two, even on zero or one inputs (Holzer, Lemma 7). -/
theorem uniformLog_iff (p q : HeadPos k w.length) (hz : A p 4 = 0) :
    HeadExec w (uniformLog L) p () q ↔
      2<C ∧ HeadFrame L.heads p q ∧
      A q=W (W (W (W (W (A p) 1 2) 2 0) 3 0) 5
        (if A p 0=0 then 0 else 1)) 6 (Nat.log2 (A p 0)) :=
  rex_iff L w (rex_log L w) p q hz
end Arithmetic
end Agafonov.Holzer
