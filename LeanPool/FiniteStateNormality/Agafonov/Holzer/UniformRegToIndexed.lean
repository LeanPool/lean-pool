/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegCall
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegLangRun
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformInputTupleSpec
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformHeadsDecide

/-!
# Register-computable functions are logspace-indexed

Holzer (2002), Lemma 7. A register program computing `g` yields a
deterministic head program deciding the graph language of `g`: it parses the
query into registers, runs the compiled program from the argument
registers, and compares the output register with the candidate.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

local notation "V" => headRegValue
local notation "H" => headRegHeads

section Concrete

/-- Register `i` occupies the heads `i*d, …, i*d+d-1`. -/
def concreteReg (M d : ℕ) (i : Fin M) : HeadReg (M*d+1) d where
  toFun t := ⟨i.val*d + t.val, by
    have h1 := t.isLt
    have h2 : (i.val+1)*d ≤ M*d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h2
    omega⟩
  inj' := by
    intro s t h
    have h' : i.val*d + s.val = i.val*d + t.val := congrArg Fin.val h
    exact Fin.ext (by omega)

/-- The concrete pairwise-disjoint register file. -/
def concreteLayout (M d : ℕ) : UniformRegLayout (M*d+1) d M where
  reg := concreteReg M d
  apart := by
    intro i j hij s t h
    have h' : i.val*d + s.val = j.val*d + t.val := congrArg Fin.val h
    have hs := s.isLt
    have ht := t.isLt
    apply hij
    apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h2 : (i.val+1)*d ≤ j.val*d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at h2
      omega
    · have h2 : (j.val+1)*d ≤ i.val*d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at h2
      omega

/-- An input layout whose registers are an injective selection of the file,
with a fresh reading head. -/
def concreteInput {M d n : ℕ} (σ : Fin n → Fin M) (hσ : Function.Injective σ) :
    UniformInputLayout (M*d+1) d n where
  registers :=
    { reg := fun j => concreteReg M d (σ j)
      apart := fun i j hij => (concreteLayout M d).apart (σ i) (σ j)
        (fun h => hij (hσ h)) }
  readHead := ⟨M*d, Nat.lt_succ_self _⟩
  readFresh := by
    rintro ⟨j, t, h⟩
    have h' : (σ j).val*d + t.val = M*d := congrArg Fin.val h
    have h2 : ((σ j).val+1)*d ≤ M*d :=
      Nat.mul_le_mul_right d (Nat.succ_le_of_lt (σ j).isLt)
    rw [Nat.succ_mul] at h2
    have := t.isLt
    omega

end Concrete

theorem rI_inj {m : ℕ} : Function.Injective (rI : Fin m → Fin (m+2)) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [rI] using this

/-- Field `i < r` of the query goes to the register of argument `i`; the
last field (the candidate) goes to the extra register. -/
def parseSigma {r m : ℕ} (ι : Fin r → Fin m) : Fin (r+1) → Fin ((m+1)+2) :=
  Fin.snoc (α := fun _ => Fin ((m+1)+2))
    (fun i => rI (Fin.castSucc (ι i))) (rI (Fin.last m))

theorem parseSigma_castSucc {r m : ℕ} (ι : Fin r → Fin m) (i : Fin r) :
    parseSigma ι i.castSucc = rI (Fin.castSucc (ι i)) := by
  simp [parseSigma]

theorem parseSigma_last {r m : ℕ} (ι : Fin r → Fin m) :
    parseSigma ι (Fin.last r) = rI (Fin.last m) := by
  simp [parseSigma]

theorem parseSigma_inj {r m : ℕ} {ι : Fin r → Fin m} (hι : Function.Injective ι) :
    Function.Injective (parseSigma ι) := by
  intro x y h
  induction x using Fin.lastCases with
  | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast y =>
          rw [parseSigma_last, parseSigma_castSucc] at h
          have := rI_inj h
          exact absurd this.symm (Fin.castSucc_lt_last _).ne
  | cast x =>
      induction y using Fin.lastCases with
      | last =>
          rw [parseSigma_last, parseSigma_castSucc] at h
          have := rI_inj h
          exact absurd this (Fin.castSucc_lt_last _).ne
      | cast y =>
          rw [parseSigma_castSucc, parseSigma_castSucc] at h
          have := hι (Fin.castSucc_injective _ (rI_inj h))
          rw [this]

section Wrapper

variable {r : ℕ} {g : (Fin r → ℕ) → ℕ}

/-- The number of physical heads. -/
def wrapK (P : RProg r g) : ℕ := (P.m+1+2)*(P.d+1)+1

/-- The register file of the wrapper. -/
def wrapLayout (P : RProg r g) : UniformRegLayout (wrapK P) (P.d+1) (P.m+1+2) :=
  concreteLayout (P.m+1+2) (P.d+1)

/-- The parse layout of the wrapper. -/
def wrapInput (P : RProg r g) : UniformInputLayout (wrapK P) (P.d+1) (r+1) :=
  concreteInput (d := P.d+1) (parseSigma P.ι) (parseSigma_inj P.inj)

/-- The program lifted to the extended register file. -/
def wrapCmd (P : RProg r g) : RCmd (P.m+1) := P.c.rmap Fin.castSucc

/-- Output register equals the candidate register. -/
def wrapCond (P : RProg r g) : RCond (P.m+1) :=
  .eq (Fin.castSucc P.out) (Fin.last P.m)

/-- The deterministic Boolean head program deciding the graph. -/
def regWrapper (P : RProg r g) : HeadProg (wrapK P) Bool :=
  headBind (uniformParseQuery (wrapInput P)) fun ok =>
    if ok then
      headSeq (uniformClear ((wrapLayout P).reg (rZ (P.m+1))))
        (headSeq ((wrapCmd P).compile (wrapLayout P))
          ((wrapCond P).compile (wrapLayout P)))
    else .ret false

theorem regWrapper_det (P : RProg r g) : HeadDet (regWrapper P) := by
  unfold regWrapper
  refine HeadDet.bind (uniformParseQuery_det _) fun ok => ?_
  by_cases h : ok = true
  · rw [ite_eq_left h]
    exact headSeq_det (uniformClear_det _)
      (headSeq_det (RCmd.compile_det _ _) (RCond.compile_det _ _))
  · rw [ite_eq_right h]
    exact HeadDet.ret false

theorem transfer_of_sound {k d m : ℕ} (L : UniformRegLayout k d (m + 2))
    (w : List Bool) (c : RCmd m) {a b : Fin m → ℕ} (p : HeadPos k w.length)
    (hp : RInv L p a) (h : RSound L w (c.compile L) a b) :
    TransferReturns w (c.compile L) p (fun _ q => RInv L q b) := by
  obtain ⟨q, hq, -, hinv⟩ := h p hp
  exact ⟨⟨(), q, hq⟩, fun r' v hv => by
    obtain ⟨-, rfl⟩ := headExec_det_unique hq (RCmd.compile_det L c) r' v hv
    exact hinv⟩

theorem transfer_cond {k d m : ℕ} (L : UniformRegLayout k d (m + 2))
    (w : List Bool) (b : RCond m) {a : Fin m → ℕ} {p : HeadPos k w.length}
    (hp : RInv L p a) :
    TransferReturns w (b.compile L) p
      (fun v q => q = p ∧ (v = true ↔ b.holds a)) := by
  obtain ⟨v, hv, hiff⟩ := rCond_exec L w b hp
  exact ⟨⟨v, p, hv⟩, fun r' q hq => by
    obtain ⟨h1, h2⟩ := headExec_det_unique hv (RCond.compile_det L b) r' q hq
    subst h1
    subst h2
    exact ⟨rfl, hiff⟩⟩

theorem ofFn_getD (l : List ℕ) (n : ℕ) (h : l.length = n) :
    List.ofFn (fun i : Fin n => l.getD i 0) = l := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD]

/-- After parsing, running the program and comparing. -/
theorem regTail (P : RProg r g) (w : List Bool) (a0 : Fin r → ℕ) (z : ℕ)
    (hw : w = holzerIndexQuery a0 z) (u : HeadPos (wrapK P) w.length)
    (hv : ∀ i : Fin r,
      V ((wrapLayout P).reg (rI (Fin.castSucc (P.ι i)))) u = a0 i)
    (hz : V ((wrapLayout P).reg (rI (Fin.last P.m))) u = z)
    (hZ : V ((wrapLayout P).reg (rZ (P.m+1))) u = 0) :
    TransferReturns w (headSeq ((wrapCmd P).compile (wrapLayout P))
      ((wrapCond P).compile (wrapLayout P))) u (fun b _ => b = true ↔ z = g a0) := by
  have hlen : w.length = holzerIndexNorm a0 + r + z := by
    rw [hw, holzerIndexQuery_length]
  have hC : rCap a0 P.d ≤ headCap w.length (P.d+1) := by
    unfold rCap headCap
    apply Nat.pow_le_pow_left
    unfold rBase
    omega
  let s' : Fin (P.m+1) → ℕ := fun j => V ((wrapLayout P).reg (rI j)) u
  have hinv : RInv (wrapLayout P) u s' := ⟨fun i => rfl, hZ⟩
  obtain ⟨b'', hrun, hout⟩ := P.spec a0 (headCap w.length (P.d+1)) hC
    (fun j => s' (Fin.castSucc j))
    (fun j => headRegValue_bound _ _)
    (fun i => hv i)
  obtain ⟨b', hrun', hb'ι, hrest⟩ := RRun.rmap (Fin.castSucc_injective _) hrun s'
    (fun i => rfl)
  have hsound := RRun.sound (wrapLayout P) w hrun'
  refine transfer_returns_bind
    (transfer_of_sound (wrapLayout P) w (wrapCmd P) u hinv hsound) ?_
  intro _ q hq
  have hc := transfer_cond (wrapLayout P) w (wrapCond P) hq
  refine transfer_returns_weaken hc ?_
  rintro b q' ⟨-, hb⟩
  rw [hb]
  unfold wrapCond
  simp only [RCond.holds]
  have h1 : b' (Fin.castSucc P.out) = g a0 := by rw [hb'ι, hout]
  have h2 : b' (Fin.last P.m) = z := by
    rw [hrest _ (fun i => (Fin.castSucc_lt_last i).ne)]
    exact hz
  rw [h1, h2]
  exact eq_comm

theorem wrapInput_reg (P : RProg r g) (j : Fin (r + 1)) :
    (wrapInput P).registers.reg j = (wrapLayout P).reg (parseSigma P.ι j) := rfl

/-- The wrapper decides graph membership, totally and soundly. -/
theorem regWrapper_returns (P : RProg r g) (w : List Bool)
    (p : HeadPos (wrapK P) w.length) :
    TransferReturns w (regWrapper P) p
      (fun b _ => b = true ↔ w ∈ HolzerIndexGraph r g) := by
  unfold regWrapper
  refine transfer_returns_bind
    (uniformParseTuple_returns (Nat.succ_pos _) (wrapInput P) w p) ?_
  rintro ok u ⟨hfr, hok, hreg⟩
  cases ok with
  | false =>
      rw [ite_eq_right Bool.false_ne_true]
      refine transfer_returns_ret ?_
      constructor
      · intro h
        exact absurd h Bool.false_ne_true
      · rintro ⟨a, ha⟩
        exfalso
        have hs : (tupleParse (r+1) w).isSome = true := by
          rw [ha, holzerIndexQuery_tuple]
          unfold holzerTuple
          have := tupleParse_code (List.ofFn (Fin.snoc (α := fun _ => ℕ) a (g a)))
          rw [List.length_ofFn] at this
          rw [this]
          rfl
        exact Bool.false_ne_true (hok.mpr hs)
  | true =>
      rw [ite_eq_left rfl]
      have hsome : (tupleParse (r+1) w).isSome = true := hok.mp rfl
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hwl, hlen⟩ := tupleParse_sound _ _ _ hl
      have hreg' := hreg l hl
      have hb : List.ofFn (fun i : Fin (r+1) => l.getD i 0) = l := ofFn_getD l _ hlen
      have hw : w = holzerIndexQuery (Fin.init (fun i : Fin (r+1) => l.getD i 0))
          (l.getD (Fin.last r) 0) := by
        rw [holzerIndexQuery_tuple]
        have := Fin.snoc_init_self (α := fun _ => ℕ) (fun i : Fin (r+1) => l.getD i 0)
        rw [this]
        unfold holzerTuple
        rw [hb]
        exact hwl
      refine transfer_returns_bind (transfer_clear _ w u) ?_
      rintro _ q ⟨hfq, hZq⟩
      have hfrm : ∀ j : Fin (P.m+1),
          V ((wrapLayout P).reg (rI j)) q = V ((wrapLayout P).reg (rI j)) u :=
        fun j => regValue_frame _ hfq (layout_reg_notMem (wrapLayout P) (rI_ne_rZ j))
      have hv : ∀ i : Fin r, V ((wrapLayout P).reg (rI (Fin.castSucc (P.ι i)))) q
          = Fin.init (fun i : Fin (r+1) => l.getD i 0) i := by
        intro i
        have h1 := hreg' i.castSucc
        rw [wrapInput_reg, parseSigma_castSucc] at h1
        rw [hfrm, h1]
        rfl
      have hz : V ((wrapLayout P).reg (rI (Fin.last P.m))) q = l.getD (Fin.last r) 0 := by
        have h1 := hreg' (Fin.last r)
        rw [wrapInput_reg, parseSigma_last] at h1
        rw [hfrm, h1]
      refine transfer_returns_weaken
        (regTail P w _ _ hw q hv hz hZq) ?_
      intro b' _ h
      rw [h, hw]
      exact (holzerIndexGraph_query g _ _).symm

theorem lindexed_polyBound (P : RProg r g) : HolzerPolyBound r g := by
  refine ⟨(r+3)^(P.d+1), P.d+1, pow_pos (by omega) _, fun a => ?_⟩
  have h1 := holzerIndexNorm_pos a
  have h2 : r ≤ holzerIndexNorm a * r := Nat.le_mul_of_pos_left r h1
  have h3 : rBase a ≤ (r+3) * holzerIndexNorm a := by
    unfold rBase
    rw [Nat.add_mul, Nat.mul_comm (holzerIndexNorm a) r] at *
    omega
  have h4 := (P.value_lt a).le
  unfold rCap at h4
  calc g a ≤ rBase a ^ (P.d+1) := h4
    _ ≤ ((r+3) * holzerIndexNorm a) ^ (P.d+1) := Nat.pow_le_pow_left h3 _
    _ = _ := mul_pow _ _ _

/-- Register computability implies logspace indexability. -/
theorem lindexed_of_regComp (h : RegComp r g) : LIndexed r g := by
  obtain ⟨P⟩ := h
  refine ⟨lindexed_polyBound P, ?_⟩
  refine uniformHeadDecide_mem (k := wrapK P) (Nat.succ_pos _) (regWrapper P)
    (regWrapper_det P) _ (fun w => ?_)
  have h := regWrapper_returns P w (headOrigin _ _)
  constructor
  · intro hw
    obtain ⟨b, v, hex⟩ := h.1
    have hb := (h.2 b v hex).mpr hw
    subst hb
    exact ⟨v, hex⟩
  · rintro ⟨v, hv⟩
    exact (h.2 true v hv).mp rfl

end Wrapper

end Agafonov.Holzer
