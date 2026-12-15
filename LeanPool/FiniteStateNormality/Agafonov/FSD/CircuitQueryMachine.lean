/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegToIndexed
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformDescentRegStep

/-!
# Logspace decoding of circuit queries

Dai, Lathrop, Lutz and Mayordomo (2004), Section 2 and Theorems 6.2–6.3.
A direct-connection query has one of three arities. Each parser accepts
exactly its terminated unary tuples, and a bounded register program tests
the parsed fields. The three tests share a physical register layout.
-/

@[expose] public section



namespace Agafonov.FSD

open Holzer Holzer.Logspace

/-- A numerical predicate represented as the language of its true unary tuples. -/
def circuitTupleLanguage {r : ℕ} (P : (Fin r → ℕ) → Prop) : Set (List Bool) :=
  {w | ∃ a, w = holzerTuple a ∧ P a}

private def queryLayout (M d : ℕ) := concreteLayout (M + 2) (2 * (d + 1))

private def queryInput {r M : ℕ} {f : (Fin r → ℕ) → ℕ}
    (P : RProg r f) (d : ℕ) (σ : Fin P.m ↪ Fin M) :
    UniformInputLayout ((M + 2) * (2 * (d + 1)) + 1) (2 * (d + 1)) r :=
  concreteInput (fun i => rI (σ (P.ι i))) (rI_inj.comp (σ.injective.comp P.inj))

private def queryTail {r M : ℕ} {f : (Fin r → ℕ) → ℕ}
    (P : RProg r f) (d : ℕ) (σ : Fin P.m ↪ Fin M) :
    HeadProg ((M + 2) * (2 * (d + 1)) + 1) Bool :=
  let L := queryLayout M d
  headSeq (uniformClear (L.reg (rZ M))) <|
    headSeq ((P.c.rmap σ).compile L) <|
      headBind (uniformZero (L.reg (rI (σ P.out)))) fun b => .ret (!b)

private def tupleTest {r M : ℕ} {f : (Fin r → ℕ) → ℕ}
    (P : RProg r f) (d : ℕ) (σ : Fin P.m ↪ Fin M) :
    HeadProg ((M + 2) * (2 * (d + 1)) + 1) Bool :=
  headBind (uniformParseTuple (queryInput P d σ)) fun b =>
    if b then queryTail P d σ else .ret false

private theorem tupleTest_det {r M : ℕ} {f : (Fin r → ℕ) → ℕ}
    (P : RProg r f) (d : ℕ) (σ : Fin P.m ↪ Fin M) :
    HeadDet (tupleTest P d σ) := by
  apply transfer_det_bind (uniformParseTuple_det _)
  intro b
  cases b with
  | false => exact HeadDet.ret false
  | true =>
      exact headSeq_det (uniformClear_det _) (headSeq_det (RCmd.compile_det _ _)
        (transfer_det_bind (uniformZero_det _) (fun v => HeadDet.ret (!v))))

private theorem tupleTest_tail_returns {r M : ℕ} {f : (Fin r → ℕ) → ℕ}
    (P : RProg r f) {d : ℕ} (hd : P.d ≤ d) (σ : Fin P.m ↪ Fin M)
    (w : List Bool) (a : Fin r → ℕ) (hw : w = holzerTuple a)
    (u : HeadPos ((M + 2) * (2 * (d + 1)) + 1) w.length)
    (hv : ∀ i, headRegValue ((queryInput P d σ).registers.reg i) u = a i) :
    TransferReturns w (queryTail P d σ) u (fun b _ => b = true ↔ f a ≠ 0) := by
  let L := queryLayout M d
  have hbase : rBase a ≤ (w.length + 2) ^ 2 := by
    have he : rBase a = w.length + 3 := by
      rw [hw, holzerTuple_length]
      unfold rBase holzerIndexNorm
      omega
    rw [he]
    nlinarith
  have hcap : rCap a P.d ≤ headCap w.length (2 * (d + 1)) := by
    unfold rCap headCap
    calc
      rBase a ^ (P.d + 1) ≤ ((w.length + 2) ^ 2) ^ (P.d + 1) :=
        Nat.pow_le_pow_left hbase _
      _ ≤ _ := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  unfold queryTail
  refine transfer_returns_bind (transfer_clear (L.reg (rZ M)) w u) ?_
  rintro _ v ⟨hframe, hz⟩
  let s : Fin M → ℕ := fun j => headRegValue (L.reg (rI j)) v
  have hentry : RInv L v s := ⟨fun _ => rfl, hz⟩
  have hargs : ∀ i, s (σ (P.ι i)) = a i := by
    intro i
    change headRegValue (L.reg (rI (σ (P.ι i)))) v = a i
    rw [regValue_frame _ hframe (layout_reg_notMem L (rI_ne_rZ _))]
    exact hv i
  obtain ⟨t, ht, hout⟩ := P.spec a _ hcap (fun j => s (σ j))
    (fun _ => headRegValue_bound _ _) hargs
  obtain ⟨t', ht', hmap, _⟩ := RRun.rmap σ.injective ht s (fun _ => rfl)
  refine transfer_returns_bind (transfer_of_sound L w _ v hentry (RRun.sound L w ht')) ?_
  intro _ q hq
  have hres : headRegValue (L.reg (rI (σ P.out))) q = f a := by
    rw [hq.1, hmap, hout]
  have hzero := (uniformZero_iff (L.reg (rI (σ P.out))) w q q
    (decide (f a = 0))).mpr ⟨rfl, by rw [hres]⟩
  have hret := headExec_det_unique hzero (uniformZero_det _)
  refine transfer_returns_bind (P := uniformZero (L.reg (rI (σ P.out))))
    (A := fun b _ => b = decide (f a = 0)) ⟨⟨_, _, hzero⟩, ?_⟩ ?_
  · intro b p hp
    exact (hret b p hp).1.symm
  · intro b p hb
    refine transfer_returns_ret ?_
    rw [hb]
    simp

private theorem tupleTest_returns {r M : ℕ} {T : (Fin r → ℕ) → Prop} [DecidablePred T]
    (P : RProg r (fun a => if T a then 1 else 0))
    {d : ℕ} (hd : P.d ≤ d) (σ : Fin P.m ↪ Fin M) (w : List Bool)
    (u : HeadPos ((M + 2) * (2 * (d + 1)) + 1) w.length) :
    TransferReturns w (tupleTest P d σ) u (fun b _ => b = true ↔ w ∈ circuitTupleLanguage T) := by
  unfold tupleTest
  refine transfer_returns_bind
    (uniformParseTuple_returns (by positivity) (queryInput P d σ) w u) ?_
  rintro b v ⟨_, hparse, hval⟩
  cases b with
  | false =>
      rw [ite_eq_right Bool.false_ne_true]
      refine transfer_returns_ret ?_
      constructor
      · exact fun h => False.elim (Bool.false_ne_true h)
      · rintro ⟨a, ha, _⟩
        have hh := tupleParse_code (List.ofFn a)
        rw [List.length_ofFn, ← show holzerTuple a = holzerTupleCode (List.ofFn a) from rfl,
          ← ha] at hh
        exact hparse.mpr (by rw [hh]; rfl)
  | true =>
      rw [ite_eq_left rfl]
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (hparse.mp rfl)
      obtain ⟨hw, hlen⟩ := tupleParse_sound _ _ _ hl
      let a : Fin r → ℕ := fun i => l.getD i 0
      have ha : w = holzerTuple a := by
        unfold holzerTuple
        rw [ofFn_getD l r hlen]
        exact hw
      refine transfer_returns_weaken (tupleTest_tail_returns P hd σ w a ha v (hval l hl)) ?_
      intro b _ hb
      rw [hb]
      have hT : (if T a then (1 : ℕ) else 0) ≠ 0 ↔ T a := by by_cases h : T a <;> simp [h]
      rw [hT]
      constructor
      · exact fun h => ⟨a, ha, h⟩
      · rintro ⟨a', ha', ht⟩
        have h : a = a' := holzerTuple_injective (ha.symm.trans ha')
        exact h ▸ ht

private def orTest {k : ℕ} (P Q : HeadProg k Bool) : HeadProg k Bool :=
  headBind P fun b => if b then .ret true else Q

private theorem orTest_det {k : ℕ} {P Q : HeadProg k Bool} (hP : HeadDet P) (hQ : HeadDet Q) :
    HeadDet (orTest P Q) := by
  refine transfer_det_bind hP (fun b => ?_)
  cases b
  · exact hQ
  · exact HeadDet.ret true

private theorem orTest_returns {k : ℕ} {P Q : HeadProg k Bool} (w : List Bool)
    (A B : Prop) (u : HeadPos k w.length)
    (hp : TransferReturns w P u (fun b _ => b = true ↔ A))
    (hq : ∀ v, TransferReturns w Q v (fun b _ => b = true ↔ B)) :
    TransferReturns w (orTest P Q) u (fun b _ => b = true ↔ A ∨ B) := by
  refine transfer_returns_bind hp (fun b v hb => ?_)
  cases b with
  | true =>
      rw [ite_eq_left rfl]
      exact transfer_returns_ret ⟨fun _ => Or.inl (hb.mp rfl), fun _ => rfl⟩
  | false =>
      rw [ite_eq_right Bool.false_ne_true]
      have hn : ¬ A := fun ha => Bool.false_ne_true (hb.mpr ha)
      exact transfer_returns_weaken (hq v) (fun b _ hh => hh.trans (by simp [hn]))

/-- Three register predicates on different fixed arities yield one
logspace decider for the union of their unary tuple languages. -/
theorem tupleQuery_logspace {r s t : ℕ}
    (P : (Fin r → ℕ) → Prop) (Q : (Fin s → ℕ) → Prop) (R : (Fin t → ℕ) → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hp : IndReg P) (hq : IndReg Q) (hr : IndReg R) :
    (circuitTupleLanguage P ∪ (circuitTupleLanguage Q ∪ circuitTupleLanguage R)) ∈ LogspaceL := by
  obtain ⟨P'⟩ := hp
  obtain ⟨Q'⟩ := hq
  obtain ⟨R'⟩ := hr
  let M := max P'.m (max Q'.m R'.m)
  let d := max P'.d (max Q'.d R'.d)
  have emb {m : ℕ} (hm : m ≤ M) : Fin m ↪ Fin M :=
    ⟨Fin.castLE hm, fun _ _ h => Fin.ext (congrArg (fun j : Fin M => j.val) h)⟩
  let σP := emb (le_max_left _ _ : P'.m ≤ M)
  let σQ := emb ((le_max_left _ _).trans (le_max_right _ _) : Q'.m ≤ M)
  let σR := emb ((le_max_right _ _).trans (le_max_right _ _) : R'.m ≤ M)
  let p := tupleTest P' d σP
  let q := tupleTest Q' d σQ
  let r := tupleTest R' d σR
  refine uniformHeadDecide_mem (Nat.succ_pos _) (orTest p (orTest q r))
    (orTest_det (tupleTest_det _ _ _) (orTest_det (tupleTest_det _ _ _) (tupleTest_det _ _ _)))
    _ (fun w => ?_)
  have h := orTest_returns w (w ∈ circuitTupleLanguage P) (w ∈ circuitTupleLanguage Q ∪
    circuitTupleLanguage R)
    (headOrigin _ w.length) (tupleTest_returns P' (le_max_left _ _) σP w _)
    (fun v => orTest_returns w (w ∈ circuitTupleLanguage Q) (w ∈ circuitTupleLanguage R) v
      (tupleTest_returns Q' ((le_max_left _ _).trans (le_max_right _ _)) σQ w v)
      (fun z => tupleTest_returns R' ((le_max_right _ _).trans (le_max_right _ _)) σR w z))
  constructor
  · intro hw
    obtain ⟨b, v, hv⟩ := h.1
    have hb := (h.2 b v hv).mpr hw
    subst b
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact (h.2 true v hv).mp rfl

end Agafonov.FSD
