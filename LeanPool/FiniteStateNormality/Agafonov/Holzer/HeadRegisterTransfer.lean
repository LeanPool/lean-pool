/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadRegisters
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Guarded register transfer

Holzer, TCS 286 (2002), Theorem 6, reverse half.
The numerical invariant for a scaled transfer is m times the
remaining source plus the destination. The loop is finite on every
entry for which this invariant is below the common capacity.
-/

@[expose] public section



namespace Agafonov.Holzer

open scoped BigOperators

/-- Total successful evaluation with a sound postcondition, at a
single input and entry position (Holzer, Theorem 6). -/
def TransferReturns {k : ℕ} {ρ : Type} (w : List Bool)
    (P : HeadProg k ρ) (u : HeadPos k w.length)
    (Q : ρ → HeadPos k w.length → Prop) : Prop :=
  (∃ r v, HeadExec w P u r v) ∧
    ∀ r v, HeadExec w P u r v → Q r v

/-- A contract supplies totality and soundness on a valid entry. -/
theorem transfer_returns_contract {k : ℕ} {ρ : Type}
    {P : HeadProg k ρ}
    {pre : (w : List Bool) → HeadPos k w.length → Prop}
    {post : (w : List Bool) → HeadPos k w.length → ρ →
      HeadPos k w.length → Prop}
    (H : HeadContract P pre post) (w : List Bool)
    (u : HeadPos k w.length) (hu : pre w u) :
    TransferReturns w P u (post w u) := by
  obtain ⟨he,hh⟩ := H.2 w u hu
  exact ⟨he,fun r v hv => (hh r v).mp hv⟩

/-- A returned result changes no physical position. -/
theorem transfer_returns_ret {k : ℕ} {ρ : Type} {w : List Bool}
    {u : HeadPos k w.length} {r : ρ}
    {Q : ρ → HeadPos k w.length → Prop} (h : Q r u) :
    TransferReturns w (.ret r) u Q := by
  refine ⟨⟨r,u,HeadExec.ret r u⟩,?_⟩
  intro s v hv
  cases hv
  exact h

/-- Sequential composition preserves totality and soundness. -/
theorem transfer_returns_bind {k : ℕ} {σ ρ : Type} [Fintype σ]
    {w : List Bool} {u : HeadPos k w.length}
    {P : HeadProg k σ} {f : σ → HeadProg k ρ}
    {A : σ → HeadPos k w.length → Prop}
    {Q : ρ → HeadPos k w.length → Prop}
    (hp : TransferReturns w P u A)
    (hf : ∀ s v, A s v → TransferReturns w (f s) v Q) :
    TransferReturns w (headBind P f) u Q := by
  obtain ⟨s,v,hv⟩ := hp.1
  obtain ⟨r,z,hz⟩ := (hf s v (hp.2 s v hv)).1
  refine ⟨⟨r,z,HeadExec.bind hv hz⟩,?_⟩
  intro r z hz
  change HeadExec w (.bind inferInstance P f) u r z at hz
  cases hz with
  | bind ha hb => exact (hf _ _ (hp.2 _ _ ha)).2 _ _ hb

/-- Syntactic determinism of finite-result sequential composition. -/
theorem transfer_det_bind {k : ℕ} {σ ρ : Type} [Fintype σ]
    {P : HeadProg k σ} {f : σ → HeadProg k ρ}
    (hp : HeadDet P) (hf : ∀ s, HeadDet (f s)) :
    HeadDet (headBind P f) :=
  HeadDet.bind hp hf

/-- Weakening a sound postcondition does not change totality. -/
theorem transfer_returns_weaken {k : ℕ} {ρ : Type}
    {w : List Bool} {u : HeadPos k w.length} {P : HeadProg k ρ}
    {A Q : ρ → HeadPos k w.length → Prop}
    (h : TransferReturns w P u A) (hq : ∀ r v, A r v → Q r v) :
    TransferReturns w P u Q :=
  ⟨h.1,fun r v hv => hq r v (h.2 r v hv)⟩

/-- A natural-valued decreasing measure certifies termination of the
finite-control loop as well as soundness of every successful execution. -/
theorem transfer_returns_loop {k : ℕ} {σ ρ : Type} [Fintype σ]
    {w : List Bool} (body : σ → HeadProg k (σ ⊕ ρ))
    (I : σ → HeadPos k w.length → Prop)
    (μ : σ → HeadPos k w.length → ℕ)
    (Q : ρ → HeadPos k w.length → Prop)
    (hbody : ∀ s u, I s u → TransferReturns w (body s) u
      (fun o v => match o with
        | .inl t => I t v ∧ μ t v < μ s u
        | .inr r => Q r v))
    (s : σ) (u : HeadPos k w.length) (hu : I s u) :
    TransferReturns w (.loop inferInstance body s) u Q := by
  have aux : ∀ m : ℕ, ∀ s u, μ s u = m → I s u →
      TransferReturns w (.loop inferInstance body s) u Q := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
        intro s u hm hI
        have hb := hbody s u hI
        constructor
        · obtain ⟨o,v,hv⟩ := hb.1
          have hh := hb.2 o v hv
          cases o with
          | inl t =>
              obtain ⟨hI',hlt⟩ := hh
              obtain ⟨r,z,hz⟩ := (ih _ (hlt.trans_le hm.le) t v rfl hI').1
              exact ⟨r,z,HeadExec.loopAgain hv hz⟩
          | inr r =>
              exact ⟨r,v,HeadExec.loopDone hv⟩
        · intro r v hv
          cases hv with
          | loopDone h => exact hb.2 _ _ h
          | loopAgain h hs =>
              have hh := hb.2 _ _ h
              obtain ⟨hI',hlt⟩ := hh
              exact (ih _ (hlt.trans_le hm.le) _ _ rfl hI').2 _ _ hs
  exact aux _ s u rfl hu

/-- Totality plus a single-valued sound postcondition yields the
two-sided execution contract, not merely a partial correctness triple. -/
theorem transfer_returns_exact {k : ℕ} {ρ : Type}
    {w : List Bool} {P : HeadProg k ρ} {u : HeadPos k w.length}
    {Q : ρ → HeadPos k w.length → Prop}
    (h : TransferReturns w P u Q)
    (hu : ∀ r v s z, Q r v → Q s z → r = s ∧ v = z) :
    (∃ r v, HeadExec w P u r v) ∧
      ∀ r v, HeadExec w P u r v ↔ Q r v := by
  refine ⟨h.1,?_⟩
  intro r v
  constructor
  · exact h.2 r v
  · intro hv
    obtain ⟨s,z,hz⟩ := h.1
    obtain ⟨hr,he⟩ := hu s z r v (h.2 s z hz) hv
    subst s
    subst z
    exact hz

/-! Radix facts used only for the numerical bounds and uniqueness
of postconditions. No digit operation is implemented here. -/

private def transferDigitValue {d b : ℕ} (f : Fin d → Fin b) : ℕ :=
  ∑ j : Fin d, ((f j).val * b^j.val)

private theorem transfer_digit_succ {d b : ℕ} (f : Fin (d + 1) → Fin b) :
    transferDigitValue f =
      (f 0).val + b * transferDigitValue (fun i : Fin d => f i.succ) := by
  unfold transferDigitValue
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  rw [Finset.mul_sum]
  apply congrArg (fun x : ℕ => (f 0).val + x)
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

private theorem transfer_digit_bound (b : ℕ) (d : ℕ) :
    ∀ f : Fin d → Fin b, transferDigitValue f < b^d := by
  induction d with
  | zero =>
      intro f
      simp [transferDigitValue]
  | succ d ih =>
      intro f
      rw [transfer_digit_succ,pow_succ']
      have h := ih (fun i : Fin d => f i.succ)
      have hm := Nat.mul_le_mul_left b (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hm
      have hf := (f 0).isLt
      omega

private theorem transfer_digit_inj (b : ℕ) (hb : 0 < b) (d : ℕ) :
    ∀ (f g : Fin d → Fin b), transferDigitValue f = transferDigitValue g → f = g := by
  induction d with
  | zero =>
      intro f g _
      funext i
      exact Fin.elim0 i
  | succ d ih =>
      intro f g he
      rw [transfer_digit_succ,transfer_digit_succ] at he
      have hm := congrArg (fun x : ℕ => x % b) he
      change ((f 0).val + b*transferDigitValue (fun i : Fin d => f i.succ))%b =
        ((g 0).val + b*transferDigitValue (fun i : Fin d => g i.succ))%b at hm
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (f 0).isLt,Nat.mod_eq_of_lt (g 0).isLt] at hm
      have ht : b*transferDigitValue (fun i : Fin d => f i.succ) =
          b*transferDigitValue (fun i : Fin d => g i.succ) := by omega
      have htail := ih _ _ (Nat.eq_of_mul_eq_mul_left hb ht)
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Fin.ext hm
      · exact congrFun htail j

/-- Every physical digit tuple is strictly below the register capacity. -/
theorem transfer_value_bound {k d n : ℕ} (R : HeadReg k d)
    (p : HeadPos k n) : headRegValue R p < headCap n d :=
  transfer_digit_bound (n+2) d (fun j => p (R j))

/-- Equal numerical values determine every digit of a register. -/
theorem transfer_value_digits {k d n : ℕ} (R : HeadReg k d)
    {p u : HeadPos k n} (h : headRegValue R p = headRegValue R u) :
    ∀ j, p (R j) = u (R j) :=
  congrFun (transfer_digit_inj (n+2) (by omega) d _ _ h)

/-- Identity frame. -/
theorem transfer_frame_refl {k n : ℕ} (A : Set (Fin k))
    (p : HeadPos k n) : HeadFrame A p p :=
  fun _ _ => rfl

/-- Frames compose along sequential computations. -/
theorem transfer_frame_trans {k n : ℕ} {A : Set (Fin k)}
    {p u v : HeadPos k n} (h : HeadFrame A p u) (h' : HeadFrame A u v) :
    HeadFrame A p v :=
  fun i hi => (h' i hi).trans (h i hi)

/-- Enlarging the allowed frame on the right. -/
theorem transfer_frame_left {k n : ℕ} {A B : Set (Fin k)}
    {p u : HeadPos k n} (h : HeadFrame A p u) : HeadFrame (A ∪ B) p u :=
  fun i hi => h i (fun ha => hi (Or.inl ha))

/-- Enlarging the allowed frame on the left. -/
theorem transfer_frame_right {k n : ℕ} {A B : Set (Fin k)}
    {p u : HeadPos k n} (h : HeadFrame B p u) : HeadFrame (A ∪ B) p u :=
  fun i hi => h i (fun hb => hi (Or.inr hb))

/-- Disjointness of digit embeddings is symmetric. -/
theorem transfer_apart_symm {k d e : ℕ} {R : HeadReg k d} {S : HeadReg k e}
    (h : HeadRegApart R S) : HeadRegApart S R :=
  fun i j he => h j i he.symm

/-- Operations framed by one register leave a disjoint register unchanged. -/
theorem transfer_other_value {k d e n : ℕ} {R : HeadReg k d} {S : HeadReg k e}
    (ha : HeadRegApart R S) {p u : HeadPos k n}
    (hf : HeadFrame (headRegHeads R) p u) :
    headRegValue S u = headRegValue S p := by
  unfold headRegValue
  apply Finset.sum_congr rfl
  intro j _
  have hn : S j ∉ headRegHeads R := by
    rintro ⟨i,hi⟩
    exact ha i j hi
  rw [hf (S j) hn]

/-- Two frames with prescribed register values determine the entire
physical endpoint. This gives exact completeness of the contracts. -/
theorem transfer_pair_unique {k d n : ℕ} (R S : HeadReg k d)
    {p u v : HeadPos k n}
    (hu : HeadFrame (headRegHeads R ∪ headRegHeads S) p u)
    (hv : HeadFrame (headRegHeads R ∪ headRegHeads S) p v)
    (hr : headRegValue R u = headRegValue R v)
    (hs : headRegValue S u = headRegValue S v) : u = v := by
  classical
  funext i
  by_cases hi : i ∈ headRegHeads R ∪ headRegHeads S
  · rcases hi with hi | hi
    · obtain ⟨j,rfl⟩ := hi
      exact transfer_value_digits R hr j
    · obtain ⟨j,rfl⟩ := hi
      exact transfer_value_digits S hs j
  · exact (hu i hi).trans (hv i hi).symm

/-! Derived guarded arithmetic, using the assumed digit specifications. -/

/-- Increment without overflow, including its exact flag and frame. -/
theorem transfer_inc_returns {k d : ℕ} {R : HeadReg k d}
    {P : HeadProg k Bool} (H : HeadIncSpec R P)
    (w : List Bool) (u : HeadPos k w.length)
    (hu : headRegValue R u + 1 < headCap w.length d) :
    TransferReturns w P u (fun f v =>
      HeadFrame (headRegHeads R) u v ∧ f = false ∧
        headRegValue R v = headRegValue R u+1) := by
  apply transfer_returns_weaken (transfer_returns_contract H w u True.intro)
  intro f v h
  obtain ⟨hf,hflag,hv⟩ := h
  refine ⟨hf,?_,?_⟩
  · rw [hflag]
    exact decide_eq_false (Nat.ne_of_lt hu)
  · rw [hv,Nat.mod_eq_of_lt hu]

/-- Decrement a strictly positive register without underflow. -/
theorem transfer_dec_returns {k d : ℕ} {R : HeadReg k d}
    {P : HeadProg k Bool} (H : HeadDecSpec R P)
    (w : List Bool) (u : HeadPos k w.length)
    (hu : 0 < headRegValue R u) :
    TransferReturns w P u (fun f v =>
      HeadFrame (headRegHeads R) u v ∧ f = false ∧
        headRegValue R v = headRegValue R u-1) := by
  apply transfer_returns_weaken (transfer_returns_contract H w u True.intro)
  intro f v h
  obtain ⟨hf,hflag,hv⟩ := h
  refine ⟨hf,?_,?_⟩
  · rw [hflag]
    exact decide_eq_false (Nat.ne_of_gt hu)
  · have hb := transfer_value_bound R u
    have he : headRegValue R u+(headCap w.length d-1) =
        (headRegValue R u-1)+headCap w.length d := by omega
    rw [hv,he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : headRegValue R u-1 < headCap w.length
      d)]

/-- A fixed number of guarded increments is finite syntax. -/
def transferAdd {k : ℕ} (inc : HeadProg k Bool) : ℕ → HeadProg k Unit
  | 0 => .ret ()
  | m+1 => headBind inc (fun carry => if carry then .ret () else transferAdd inc m)

/-- Every continuation of the bounded increment program is deterministic. -/
theorem transfer_add_det {k : ℕ} (inc : HeadProg k Bool) (hi : HeadDet inc)
    (m : ℕ) : HeadDet (transferAdd inc m) := by
  induction m with
  | zero => exact HeadDet.ret ()
  | succ m ih =>
      change HeadDet (headBind inc (fun carry => if carry then .ret () else transferAdd inc m))
      apply transfer_det_bind hi
      intro f
      cases f
      · exact ih
      · exact HeadDet.ret ()

/-- A bounded number of increments realizes ordinary addition whenever
the sum fits in the physical register (Holzer, Theorem 6). -/
theorem transfer_add_returns {k d : ℕ} {R : HeadReg k d}
    {inc : HeadProg k Bool} (hi : HeadIncSpec R inc)
    (w : List Bool) (m : ℕ) (u : HeadPos k w.length)
    (hu : headRegValue R u + m < headCap w.length d) :
    TransferReturns w (transferAdd inc m) u (fun _ v =>
      HeadFrame (headRegHeads R) u v ∧ headRegValue R v = headRegValue R u+m) := by
  induction m generalizing u with
  | zero =>
      apply transfer_returns_ret
      exact ⟨transfer_frame_refl _ _,(Nat.add_zero _).symm⟩
  | succ m ih =>
      change TransferReturns w
        (headBind inc (fun carry => if carry then .ret () else transferAdd inc m)) u _
      refine transfer_returns_bind (transfer_inc_returns hi w u (by omega)) ?_
      intro f v hv
      obtain ⟨hf,hflag,hv⟩ := hv
      subst f
      have hc : headRegValue R v+m < headCap w.length d := by omega
      apply transfer_returns_weaken (ih v hc)
      intro _ z hz
      exact ⟨transfer_frame_trans hf hz.1,by omega⟩

/-- One scaled-transfer iteration: a zero source returns, otherwise
decrement the source and add m to the destination. Guards on impossible
flags give deterministic behavior also off the valid domain. -/
def transferScaledBody {k : ℕ} (zero dec inc : HeadProg k Bool)
    (m : ℕ) : Unit → HeadProg k (Unit ⊕ Unit) :=
  fun _ => headBind zero (fun z =>
    if z then .ret (.inr ())
    else headBind dec (fun borrow =>
      if borrow then .ret (.inr ())
      else headSeq (transferAdd inc m) (.ret (.inl ()))))

/-- The scaled-transfer program has a singleton finite loop control. -/
def transferScaled {k : ℕ} (zero dec inc : HeadProg k Bool)
    (m : ℕ) : HeadProg k Unit :=
  .loop (inferInstance : Fintype Unit) (transferScaledBody zero dec inc m) ()

/-- The scaled transfer is globally syntactically deterministic. -/
theorem transfer_scaled_det {k : ℕ} (zero dec inc : HeadProg k Bool)
    (hz : HeadDet zero) (hd : HeadDet dec) (hi : HeadDet inc)
    (m : ℕ) : HeadDet (transferScaled zero dec inc m) := by
  unfold transferScaled
  apply HeadDet.loop ()
  intro s
  unfold transferScaledBody
  apply transfer_det_bind hz
  intro z
  cases z
  · apply transfer_det_bind hd
    intro b
    cases b
    · exact transfer_det_bind (transfer_add_det inc hi m) (fun _ => HeadDet.ret (Sum.inl ()))
    · exact HeadDet.ret (Sum.inr ())
  · exact HeadDet.ret (Sum.inr ())

private theorem transfer_scaled_body_returns {k d : ℕ} {R S : HeadReg k d}
    (ha : HeadRegApart R S) {zero dec inc : HeadProg k Bool}
    (hz : HeadZeroSpec R zero) (hd : HeadDecSpec R dec) (hi : HeadIncSpec S inc)
    (m : ℕ) (w : List Bool) (p u : HeadPos k w.length)
    (hc : m * headRegValue R p + headRegValue S p < headCap w.length d)
    (hf : HeadFrame (headRegHeads R ∪ headRegHeads S) p u)
    (he : m * headRegValue R u + headRegValue S u = m * headRegValue R p + headRegValue S p)
    (s : Unit) :
    TransferReturns w (transferScaledBody zero dec inc m s) u
      (fun o v => match o with
        | .inl _ =>
            (HeadFrame (headRegHeads R ∪ headRegHeads S) p v ∧
              m*headRegValue R v+headRegValue S v = m*headRegValue R p+headRegValue S p) ∧
              headRegValue R v < headRegValue R u
        | .inr _ =>
            HeadFrame (headRegHeads R ∪ headRegHeads S) p v ∧
              headRegValue R v = 0 ∧
              headRegValue S v = m*headRegValue R p+headRegValue S p) := by
  unfold transferScaledBody
  refine transfer_returns_bind (transfer_returns_contract hz w u True.intro) ?_
  intro z v hv
  obtain ⟨hp,hflag⟩ := hv
  subst v
  by_cases hzero : headRegValue R u = 0
  · have ht : z = true := by simp [hflag,hzero]
    subst ht
    rw [ite_eq_left rfl]
    apply transfer_returns_ret
    refine ⟨hf,hzero,?_⟩
    rw [hzero,Nat.mul_zero,Nat.zero_add] at he
    exact he
  · have hpos : 0 < headRegValue R u := Nat.pos_of_ne_zero hzero
    have ht : z = false := by simp [hflag,hzero]
    subst ht
    rw [ite_eq_right Bool.false_ne_true]
    refine transfer_returns_bind (transfer_dec_returns hd w u hpos) ?_
    intro b v hv
    obtain ⟨hframe,hborrow,hval⟩ := hv
    subst b
    have hS := transfer_other_value ha hframe
    have hm : m*(headRegValue R u-1)+m = m*headRegValue R u := by
      obtain ⟨n,hn⟩ : ∃ n, headRegValue R u = n+1 :=
        ⟨headRegValue R u-1,by omega⟩
      rw [hn,Nat.add_sub_cancel]
      exact (Nat.mul_succ m n).symm
    have hroom : headRegValue S v+m < headCap w.length d := by omega
    change TransferReturns w
      (headSeq (transferAdd inc m) (.ret (Sum.inl ()))) v _
    unfold headSeq
    refine transfer_returns_bind (transfer_add_returns hi w m v hroom) ?_
    intro a z hz'
    cases a
    apply transfer_returns_ret
    have hR := transfer_other_value (transfer_apart_symm ha) hz'.1
    have hT : HeadFrame (headRegHeads R ∪ headRegHeads S) p z :=
      transfer_frame_trans (transfer_frame_trans hf (transfer_frame_left hframe))
        (transfer_frame_right hz'.1)
    refine ⟨⟨hT,?_⟩,?_⟩
    · rw [hR,hval,hz'.2,hS]
      omega
    · omega

/-- Scaled guarded transfer, preserving the sum invariant and
clearing the source. Both totality and soundness use the source
value as a decreasing natural measure (Holzer, Theorem 6). -/
theorem transfer_scaled_returns {k d : ℕ} {R S : HeadReg k d}
    (ha : HeadRegApart R S) {zero dec inc : HeadProg k Bool}
    (hz : HeadZeroSpec R zero) (hd : HeadDecSpec R dec) (hi : HeadIncSpec S inc)
    (m : ℕ) (w : List Bool) (p : HeadPos k w.length)
    (hc : m * headRegValue R p + headRegValue S p < headCap w.length d) :
    TransferReturns w (transferScaled zero dec inc m) p (fun _ v =>
      HeadFrame (headRegHeads R ∪ headRegHeads S) p v ∧
      headRegValue R v = 0 ∧
      headRegValue S v = m*headRegValue R p+headRegValue S p) := by
  unfold transferScaled
  apply transfer_returns_loop (transferScaledBody zero dec inc m)
    (fun _ u => HeadFrame (headRegHeads R ∪ headRegHeads S) p u ∧
      m*headRegValue R u+headRegValue S u = m*headRegValue R p+headRegValue S p)
    (fun _ u => headRegValue R u)
  · intro s u hu
    refine transfer_returns_weaken
      (transfer_scaled_body_returns ha hz hd hi m w p u hc hu.1 hu.2 s) ?_
    intro o v h
    cases o <;> exact h
  · exact ⟨transfer_frame_refl _ _,rfl⟩

/-- Holzer, Theorem 6: ordinary guarded transfer follows from the
assumed modular digit operations. No digit program is reimplemented. -/
theorem headTransfer_of_digitOps : HeadDigitOpsStatement → HeadTransferStatement := by
  intro h k d R S ha
  obtain ⟨_incA,decA,zeroA,_fullA,_clearA,_hiR,hdR,hzR,_hfR,_hcR⟩ := h k d R
  obtain ⟨incS,_decS,_zeroS,_fullS,_clearS,hiS,_hdS,_hzS,_hfS,_hcS⟩ := h k d S
  refine ⟨transferScaled zeroA decA incS 1,ha,?_⟩
  refine ⟨transfer_scaled_det zeroA decA incS hzR.1 hdR.1 hiS.1 1,?_⟩
  intro w p hp
  have hc : 1*headRegValue R p+headRegValue S p < headCap w.length d := by
    rw [Nat.one_mul]
    exact hp
  have hs := transfer_scaled_returns ha hzR hdR hiS 1 w p hc
  simp only [Nat.one_mul] at hs
  apply transfer_returns_exact hs
  intro a u b v hu hv
  exact ⟨Subsingleton.elim a b,transfer_pair_unique R S hu.1 hv.1
    (hu.2.1.trans hv.2.1.symm) (hu.2.2.trans hv.2.2.symm)⟩

end Agafonov.Holzer
