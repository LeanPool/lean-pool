/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.AccountSimulation
public import LeanPool.FiniteStateNormality.Agafonov.FSD.CompressionRecords
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch33PrefixCodes
public import Mathlib.Data.List.Induction

/-!
# Lossless block coding from a single account

Dai, Lathrop, Lutz and Mayordomo (2004), Construction 7.8 and
Lemmas 7.9–7.10. Store an incomplete block in the state. On
completion, emit the prefix code for the block's starting state.
-/

@[expose] public section



namespace Agafonov.FSD

open scoped BigOperators

noncomputable section

open Classical in
private def decodeBinaryLetter (b : Fin 2) : Bool := decide (b = 1)

open Classical in
private theorem encode_decoded (w : List (Fin 2)) : (w.map decodeBinaryLetter).map encodeBit =
  w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : encodeBit (decodeBinaryLetter a) = a := by fin_cases a <;> rfl
    rw [List.map_cons, List.map_cons, ha, ih]

open Classical in
/-- Kraft sufficiency supplies codewords of the exact prescribed lengths (DLLM 7.8). -/
theorem compressionPrefixCode_holds : compressionPrefixCodeStatement := by
  intro k p hp hsum
  let l (u : Compressor.Block k) := 1 + ⌈Real.logb 2 ((p u)⁻¹)⌉₊
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hb : (1 : ℝ) < 2 := by norm_num
  have hw (u : Compressor.Block k) : ((2 : ℝ)⁻¹) ^ l u ≤ p u := by
    have he : -Real.logb 2 (p u) ≤ (⌈Real.logb 2 ((p u)⁻¹)⌉₊ : ℝ) := by
      rw [← Real.logb_inv]
      exact Nat.le_ceil _
    have hle : -(l u : ℝ) ≤ Real.logb 2 (p u) := by
      simp only [l, Nat.cast_add, Nat.cast_one]
      linarith
    calc
      _ = (2 : ℝ) ^ (-(l u : ℝ)) := by rw [Real.rpow_neg h₂.le, Real.rpow_natCast, inv_pow]
      _ ≤ (2 : ℝ) ^ Real.logb 2 (p u) := Real.rpow_le_rpow_of_exponent_le hb.le hle
      _ = _ := Real.rpow_logb h₂ hb.ne' (hp u)
  have hK : (∑ u, ((2 : ℝ)⁻¹) ^ l u) ≤ 1 :=
    (Finset.sum_le_sum (fun u _ => hw u)).trans_eq hsum
  obtain ⟨code,hfree,hlen⟩ := Becher.kraft_exists_prefix_free 2 (by decide) l
    (fun u => Nat.le_add_right _ _) (by exact hK)
  refine ⟨fun u => (code u).map decodeBinaryLetter, ?_, ?_⟩
  · rintro u v ⟨t, ht⟩
    by_contra hne
    apply hfree u v hne
    refine ⟨t.map encodeBit, ?_⟩
    have he := congrArg (List.map encodeBit) ht
    simpa only [List.map_append, encode_decoded] using he
  · intro u
    rw [List.length_map, hlen]

open Classical in
private theorem return_pos (G : Gambler) (hG : G.nonvanishing) (j : Fin G.accounts)
    (q : Fin G.states) (u : Word) : 0 < G.multiplier j q u := by
  induction u generalizing q with
  | nil => exact zero_lt_one
  | cons b u ih =>
    have hp : 0 < (if b then G.bet q j else 1 - G.bet q j) := by
      cases b
      · exact sub_pos.mpr (hG q j).2
      · exact (hG q j).1
    exact mul_pos (mul_pos (by norm_num) hp) (ih _)

open Classical in
private theorem unit_seed (G : Gambler) (h : G.accounts = 1) (hcap : G.capital [] = 1) :
    G.seed (G.sole h) = 1 := by
  rwa [G.capital_single h, Gambler.multiplier, mul_one] at hcap

open Classical in
private theorem rebase_capital (G : Gambler) (h : G.accounts = 1) (hcap : G.capital [] = 1)
    (q : Fin G.states) (w : Word) :
    ({G with start := q} : Gambler).capital w = G.multiplier (G.sole h) q w := by
  let H : Gambler := {G with start := q}
  have hH : H.accounts = 1 := h
  have hret (z : Fin G.states) (u : Word) :
      H.multiplier (H.sole hH) z u = G.multiplier (G.sole h) z u := by
    induction u generalizing z with
    | nil => rfl
    | cons b u ih =>
      change (2 * (if b then G.bet z (G.sole h) else 1-G.bet z (G.sole h))) *
        H.multiplier (H.sole hH) (G.step z b) u =
        (2 * (if b then G.bet z (G.sole h) else 1-G.bet z (G.sole h))) *
          G.multiplier (G.sole h) (G.step z b) u
      rw [ih]
  change H.capital w = _
  rw [H.capital_single hH, hret]
  change G.seed (G.sole h) * G.multiplier (G.sole h) q w = _
  rw [unit_seed G h hcap, one_mul]

open Classical in
private theorem blockProbability_pos (G : Gambler) (h : G.accounts = 1) (hG : G.nonvanishing)
    (hcap : G.capital [] = 1) (q : Fin G.states) {k : ℕ} (u : Compressor.Block k) :
    0 < gamblerBlockProbability G q u := by
  unfold gamblerBlockProbability
  rw [rebase_capital G h hcap]
  exact div_pos (return_pos G hG _ q _) (by positivity)

open Classical in
private theorem blockProbability_sum (G : Gambler) (hcap : G.capital [] = 1)
    (q : Fin G.states) (k : ℕ) : (∑ u : Compressor.Block k, gamblerBlockProbability G q u) = 1 := by
  let H := {G with start := q}
  have hH : H.capital [] = 1 := by
    simpa only [Gambler.capital, Gambler.multiplier, mul_one] using hcap
  have hlevel := gale_level_sum (H.isGale (s := 1) zero_le_one) [] k
  simp only [Gambler.gale, List.nil_append, sub_self, zero_mul, Real.rpow_zero, one_mul,
    Real.rpow_natCast, hH, Rat.cast_one, mul_one] at hlevel
  have hsum : (∑ u : Compressor.Block k, H.capital (List.ofFn u)) = (2 : ℚ)^k := by
    exact_mod_cast hlevel
  unfold gamblerBlockProbability
  rw [← Finset.sum_div, hsum, div_self (by positivity : (2 : ℚ)^k ≠ 0)]

open Classical in
private def bufferCodeEquiv (G : Gambler) (k : ℕ) :
    Fin G.states × Compressor.Buffer k ≃ Fin (Fintype.card (Fin G.states × Compressor.Buffer k)) :=
  Fintype.equivFin _

open Classical in
private def tupleOfWord {k : ℕ} (u : Word) (h : u.length = k) : Compressor.Block k :=
  fun i => u.get ⟨i.val, h ▸ i.isLt⟩

open Classical in
private theorem tupleOfWord_word {k : ℕ} (u : Word) (h : u.length = k) :
    List.ofFn (tupleOfWord u h) = u := by
  subst k
  exact List.ofFn_get _

open Classical in
private def bufferEdge (G : Gambler) {k : ℕ} (hk : 0 < k)
    (code : Fin G.states → Compressor.Block k → Word)
    (q : Fin G.states) (r : Compressor.Buffer k) (b : Bool) :
    Word × (Fin G.states × Compressor.Buffer k) :=
  let v := r.word ++ [b]
  if h : v.length < k then ([], q, Compressor.Buffer.ofWord v h)
  else
    let hv : v.length = k := by
      have hr := r.word_length_lt
      dsimp only [v] at h ⊢
      simp only [List.length_append, List.length_singleton] at h ⊢
      omega
    (code q (tupleOfWord v hv), G.runFrom q v, Compressor.emptyBuffer hk)

open Classical in
private def bufferCoder (G : Gambler) (k : ℕ) (hk : 0 < k)
    (code : Fin G.states → Compressor.Block k → Word) : Compressor where
  states := Fintype.card (Fin G.states × Compressor.Buffer k)
  start := bufferCodeEquiv G k (G.start, Compressor.emptyBuffer hk)
  step i b :=
    let (q, r) := (bufferCodeEquiv G k).symm i
    bufferCodeEquiv G k (bufferEdge G hk code q r b).2
  out i b :=
    let (q, r) := (bufferCodeEquiv G k).symm i
    (bufferEdge G hk code q r b).1

-- This is the transition clause of GamblerCompressorSpec.
open Classical in
private abbrev BufferCodeTransitions (G : Gambler) {k : ℕ} (hk : 0 < k) (C : Compressor)
    (e : Fin C.states ≃ Fin G.states × Compressor.Buffer k)
    (code : Fin G.states → Compressor.Block k → Word) : Prop :=
  ∀ (q : Fin G.states) (r : Compressor.Buffer k) (b : Bool),
    let v := r.word ++ [b]
    let p := e.symm (q,r)
    let t := e (C.step p b)
    if v.length < k then
      t.1 = q ∧ t.2.word = v ∧ C.out p b = []
    else
      t = (G.runFrom q v, Compressor.emptyBuffer hk) ∧
      ∃ u : Compressor.Block k, List.ofFn u = v ∧ C.out p b = code q u

open Classical in
private theorem bufferCoder_transitions (G : Gambler) (k : ℕ) (hk : 0 < k)
    (code : Fin G.states → Compressor.Block k → Word) :
    BufferCodeTransitions G hk (bufferCoder G k hk code) (bufferCodeEquiv G k).symm code := by
  intro q r b
  let v := r.word ++ [b]
  have hs : ((bufferCodeEquiv G k).symm
      ((bufferCoder G k hk code).step (bufferCodeEquiv G k (q,r)) b)) =
      (bufferEdge G hk code q r b).2 := by
    simp only [bufferCoder, Equiv.symm_apply_apply]
  have ho : (bufferCoder G k hk code).out (bufferCodeEquiv G k (q,r)) b =
      (bufferEdge G hk code q r b).1 := by
    simp only [bufferCoder, Equiv.symm_apply_apply]
  let t := (bufferCodeEquiv G k).symm
    ((bufferCoder G k hk code).step (bufferCodeEquiv G k (q,r)) b)
  change (if v.length < k then t.1 = q ∧ t.2.word = v ∧
      (bufferCoder G k hk code).out (bufferCodeEquiv G k (q,r)) b = []
    else t = (G.runFrom q v, Compressor.emptyBuffer hk) ∧
      ∃ u : Compressor.Block k, List.ofFn u = v ∧
       (bufferCoder G k hk code).out (bufferCodeEquiv G k (q,r)) b = code q u)
  rw [ho, show t = (bufferEdge G hk code q r b).2 from hs]
  by_cases hv : v.length < k
  · rw [ite_eq_left hv]
    simp only [bufferEdge, show r.word ++ [b] = v from rfl, dite_eq_left hv,
      Compressor.Buffer.word_ofWord, and_self]
  · rw [ite_eq_right hv]
    have hlen : v.length = k := by
      have hr := r.word_length_lt
      have he : v.length = r.word.length + 1 := by simp only [v, List.length_append,
        List.length_singleton]
      omega
    refine ⟨?_, tupleOfWord v hlen, tupleOfWord_word v hlen, ?_⟩
    · simp only [bufferEdge, show r.word ++ [b] = v from rfl, dite_eq_right hv]
    · simp only [bufferEdge, show r.word ++ [b] = v from rfl, dite_eq_right hv]
      rfl

open Classical in
private theorem bufferWord_short (G : Gambler) {k : ℕ} (hk : 0 < k) (C : Compressor)
    (e : Fin C.states ≃ Fin G.states × Compressor.Buffer k)
    (code : Fin G.states → Compressor.Block k → Word)
    (hs : BufferCodeTransitions G hk C e code) (q : Fin G.states)
    (w : Word) (hw : w.length < k) :
    let p := e.symm (q, Compressor.emptyBuffer hk)
    (e (C.endStateFrom p w)).1 = q ∧ (e (C.endStateFrom p w)).2.word = w ∧
      C.outputFrom p w = [] := by
  dsimp only
  induction w using List.reverseRecOn with
  | nil =>
    have he : (Compressor.emptyBuffer hk).word = [] := List.ofFn_zero
    simp only [Compressor.endStateFrom, Compressor.outputFrom, Compressor.runFrom,
      Equiv.apply_symm_apply, he, and_self]
  | append_singleton w b ih =>
    let p := e.symm (q, Compressor.emptyBuffer hk)
    let t := e (C.endStateFrom p w)
    have hw' : w.length < k := by
      rw [List.length_append, List.length_singleton] at hw
      omega
    obtain ⟨h₁,h₂,h₃⟩ := ih hw'
    have ht : t.1 = q := h₁
    have hv : t.2.word ++ [b] = w ++ [b] := congrArg (· ++ [b]) h₂
    have hstep := hs t.1 t.2 b
    change (if (t.2.word ++ [b]).length < k then _ else _) at hstep
    rw [hv, ite_eq_left hw] at hstep
    have heq : e.symm (t.1,t.2) = C.endStateFrom p w := e.symm_apply_apply _
    obtain ⟨hstate,hword,hout⟩ := hstep
    rw [heq] at hstate hword hout
    rw [C.endStateFrom_append, C.outputFrom_append, h₃, List.nil_append]
    change (e (C.step (C.endStateFrom p w) b)).1 = q ∧
      (e (C.step (C.endStateFrom p w) b)).2.word = w++[b] ∧
      C.out (C.endStateFrom p w) b ++ [] = []
    exact ⟨hstate.trans ht, hword, (List.append_nil _).trans hout⟩

open Classical in
private theorem bufferWord_complete (G : Gambler) {k : ℕ} (hk : 0 < k) (C : Compressor)
    (e : Fin C.states ≃ Fin G.states × Compressor.Buffer k)
    (code : Fin G.states → Compressor.Block k → Word)
    (hs : BufferCodeTransitions G hk C e code) (q : Fin G.states)
    (u : Compressor.Block k) :
    let p := e.symm (q, Compressor.emptyBuffer hk)
    C.runFrom p (List.ofFn u) =
      (code q u, e.symm (G.runFrom q (List.ofFn u), Compressor.emptyBuffer hk)) := by
  dsimp only
  let w := List.ofFn u
  have hw : w.length = k := List.length_ofFn
  have hx (v : Word) (hv : 0 < v.length) : ∃ a b, v = a ++ [b] := by
    induction v using List.reverseRecOn with
    | nil => exact (by simp only [List.length_nil] at hv; omega)
    | append_singleton a b _ => exact ⟨a,b,rfl⟩
  obtain ⟨a,b,ha⟩ := hx w (hw.symm ▸ hk)
  have hshort : a.length < k := by
    rw [ha, List.length_append, List.length_singleton] at hw
    omega
  let p := e.symm (q, Compressor.emptyBuffer hk)
  let t := e (C.endStateFrom p a)
  obtain ⟨h₁,h₂,h₃⟩ := bufferWord_short G hk C e code hs q a hshort
  have hv : t.2.word ++ [b] = w := (congrArg (· ++ [b]) h₂).trans ha.symm
  have heq : e.symm (t.1,t.2) = C.endStateFrom p a := e.symm_apply_apply _
  have hstep := hs t.1 t.2 b
  change (if (t.2.word ++ [b]).length < k then _ else _) at hstep
  rw [hv, hw, ite_eq_right (lt_irrefl k)] at hstep
  obtain ⟨hstate,v,hv',hout⟩ := hstep
  rw [heq, h₁] at hstate hout
  have huv : v = u := List.ofFn_injective hv'
  subst v
  change C.runFrom p w = _
  conv_lhs => rw [ha, C.runFrom_append]
  change (C.outputFrom p a ++ (C.out (C.endStateFrom p a) b ++ []),
    C.step (C.endStateFrom p a) b) = _
  rw [h₃, List.nil_append, List.append_nil, hout, e.eq_symm_apply.mpr hstate]

open Classical in
private theorem bufferCode_injective (G : Gambler) {k : ℕ} (hk : 0 < k) (C : Compressor)
    (e : Fin C.states ≃ Fin G.states × Compressor.Buffer k)
    (code : Fin G.states → Compressor.Block k → Word)
    (hf : ∀ q, CompressionPrefixFree (code q)) (hn : ∀ q u, code q u ≠ [])
    (hs : BufferCodeTransitions G hk C e code) (q : Fin G.states) :
    Function.Injective (C.runFrom (e.symm (q, Compressor.emptyBuffer hk))) := by
  intro w v
  induction hw : w.length using Nat.strong_induction_on generalizing w v q with
  | ind n ih =>
    intro he
    let p := e.symm (q, Compressor.emptyBuffer hk)
    have ho : C.outputFrom p w = C.outputFrom p v := congrArg Prod.fst he
    have ht : C.endStateFrom p w = C.endStateFrom p v := congrArg Prod.snd he
    have hlong (x : Word) (hx : k ≤ x.length) : ∃ u : Compressor.Block k,
        List.ofFn u = x.take k ∧
        C.runFrom p x = (code q u ++ (C.runFrom
          (e.symm (G.runFrom q (List.ofFn u), Compressor.emptyBuffer hk)) (x.drop k)).1,
          (C.runFrom (e.symm (G.runFrom q (List.ofFn u),
            Compressor.emptyBuffer hk)) (x.drop k)).2) := by
      let a := x.take k
      have ha : a.length = k := by simp only [a, List.length_take, min_eq_left hx]
      let u := tupleOfWord a ha
      have hu : List.ofFn u = a := tupleOfWord_word a ha
      refine ⟨u,hu,?_⟩
      have hj : x = List.ofFn u ++ x.drop k := by
        rw [hu]
        exact (List.take_append_drop k x).symm
      conv_lhs => rw [hj, C.runFrom_append, bufferWord_complete G hk C e code hs q u]
    by_cases hwl : w.length < k
    · obtain ⟨_,hw',how⟩ := bufferWord_short G hk C e code hs q w hwl
      rcases lt_or_ge v.length k with hvl | hvl
      · obtain ⟨_,hv',_⟩ := bufferWord_short G hk C e code hs q v hvl
        exact hw'.symm.trans ((congrArg (fun t => (e t).2.word) ht).trans hv')
      · obtain ⟨u,_,hu⟩ := hlong v hvl
        have hu' := congrArg Prod.fst hu
        change C.outputFrom p v = _ at hu'
        rw [how, hu'] at ho
        exact (hn q u (List.append_eq_nil_iff.mp ho.symm).1).elim
    · obtain ⟨u,hu,hu'⟩ := hlong w (le_of_not_gt hwl)
      rcases lt_or_ge v.length k with hvl | hvl
      · obtain ⟨_,_,hov⟩ := bufferWord_short G hk C e code hs q v hvl
        have hu' := congrArg Prod.fst hu'
        change C.outputFrom p w = _ at hu'
        rw [hov, hu'] at ho
        exact (hn q u (List.append_eq_nil_iff.mp ho).1).elim
      · obtain ⟨b,hb,hb'⟩ := hlong v hvl
        have hwo := congrArg Prod.fst hu'
        have hvo := congrArg Prod.fst hb'
        change C.outputFrom p w = _ at hwo
        change C.outputFrom p v = _ at hvo
        rw [hwo, hvo] at ho
        have huf : (code q u).IsPrefix (C.outputFrom p w) := ⟨_, hwo.symm⟩
        have hvf : (code q b).IsPrefix (C.outputFrom p w) := ⟨_,
          ((congrArg Prod.fst he).trans hvo).symm⟩
        have hub : u = b := by
          rcases List.prefix_or_prefix_of_prefix huf hvf with h | h
          · exact hf q u b h
          · exact (hf q b u h).symm
        subst b
        have htail : C.runFrom (e.symm (G.runFrom q (List.ofFn u),
          Compressor.emptyBuffer hk)) (w.drop k) =
            C.runFrom (e.symm (G.runFrom q (List.ofFn u),
              Compressor.emptyBuffer hk)) (v.drop k) := by
          refine Prod.ext (List.append_cancel_left ho) ?_
          have hws := congrArg Prod.snd hu'
          have hvs := congrArg Prod.snd hb'
          exact hws.symm.trans ((congrArg Prod.snd he).trans hvs)
        have hlt : (w.drop k).length < n := by rw [List.length_drop]; omega
        have hz : w.drop k = v.drop k := ih _ hlt (G.runFrom q (List.ofFn u)) rfl htail
        calc
          w = w.take k ++ w.drop k := (List.take_append_drop _ _).symm
          _ = v.take k ++ v.drop k := by rw [← hu, ← hb, hz]
          _ = v := List.take_append_drop _ _

open Classical in
/-- One positive rational account determines a lossless block-code compressor (DLLM 7.8). -/
theorem gamblerCompressorConstruction_holds : gamblerCompressorConstructionStatement := by
  intro G k hk h hG hcap
  have hsum (q : Fin G.states) :
      (∑ u : Compressor.Block k, (gamblerBlockProbability G q u : ℝ)) = 1 := by
    exact_mod_cast blockProbability_sum G hcap q k
  have hex (q : Fin G.states) := compressionPrefixCode_holds k
    (fun u => (gamblerBlockProbability G q u : ℝ))
    (fun u => by exact_mod_cast blockProbability_pos G h hG hcap q u) (hsum q)
  choose code hf hl using hex
  let C := bufferCoder G k hk code
  let e := (bufferCodeEquiv G k).symm
  have hstart : e C.start = (G.start, Compressor.emptyBuffer hk) :=
    Equiv.symm_apply_apply _ _
  have hs := bufferCoder_transitions G k hk code
  have hn (q u) : code q u ≠ [] := by
    intro hnil
    have hlen := hl q u
    rw [hnil, List.length_nil] at hlen
    omega
  refine ⟨C, ⟨e,code,hstart,hf,hl,hs⟩, ?_⟩
  unfold Compressor.IL
  exact bufferCode_injective G hk C e code hf hn hs G.start

open Classical in
private theorem code_cost_le (G : Gambler) (h : G.accounts = 1) (hG : G.nonvanishing)
    (hcap : G.capital [] = 1) {k : ℕ} (q : Fin G.states) (u : Compressor.Block k)
    (v : Word) (hlen : v.length = 1 + ⌈Real.logb 2 ((gamblerBlockProbability G q u : ℝ)⁻¹)⌉₊) :
    (v.length : ℝ) ≤ (k : ℝ) + 2 -
      Real.logb 2 (G.multiplier (G.sole h) q (List.ofFn u) : ℝ) := by
  let p : ℝ := gamblerBlockProbability G q u
  let r : ℝ := G.multiplier (G.sole h) q (List.ofFn u)
  have hpos : 0 < p := by dsimp only [p]; exact_mod_cast blockProbability_pos G h hG hcap q u
  have hr : 0 < r := by dsimp only [r]; exact_mod_cast return_pos G hG (G.sole h) q (List.ofFn u)
  have hp : p ≤ 1 := by
    have hp' : gamblerBlockProbability G q u ≤ 1 := by
      rw [← blockProbability_sum G hcap q k]
      exact Finset.single_le_sum (fun v _ => (blockProbability_pos G h hG hcap q v).le)
        (Finset.mem_univ u)
    dsimp only [p]
    exact_mod_cast hp'
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hlog : 0 ≤ Real.logb 2 p⁻¹ := Real.logb_nonneg h2 ((one_le_inv₀ hpos).2 hp)
  have hp' : p = r / (2 : ℝ)^k := by
    dsimp only [p,r,gamblerBlockProbability]
    rw [rebase_capital G h hcap]
    push_cast
    rfl
  have he : Real.logb 2 p⁻¹ = (k : ℝ) - Real.logb 2 r := by
    rw [hp', Real.logb_inv, Real.logb_div hr.ne' (by positivity : (2 : ℝ)^k ≠ 0),
      Real.logb_pow, Real.logb_self_eq_one h2, mul_one]
    ring
  have hceil : (⌈Real.logb 2 p⁻¹⌉₊ : ℝ) ≤ (k : ℝ) - Real.logb 2 r + 1 :=
    ((Nat.ceil_lt_add_one hlog).le).trans_eq (congrArg (· + 1) he)
  change v.length = 1 + ⌈Real.logb 2 p⁻¹⌉₊ at hlen
  rw [hlen, Nat.cast_add, Nat.cast_one]
  change _ ≤ (k : ℝ) + 2 - Real.logb 2 r
  linarith

open Classical in
private theorem bufferCode_output_bound (G : Gambler) (h : G.accounts = 1) (hG : G.nonvanishing)
    (hcap : G.capital [] = 1) {k : ℕ} (hk : 0 < k) (C : Compressor)
    (e : Fin C.states ≃ Fin G.states × Compressor.Buffer k)
    (code : Fin G.states → Compressor.Block k → Word)
    (hl : ∀ q u, (code q u).length = 1 + ⌈Real.logb 2 ((gamblerBlockProbability G q u : ℝ)⁻¹)⌉₊)
    (hs : BufferCodeTransitions G hk C e code) (q : Fin G.states) (w : Word) :
    ((C.outputFrom (e.symm (q,Compressor.emptyBuffer hk)) w).length : ℝ) ≤
      (1 + 2/(k : ℝ)) * w.length - Real.logb 2 (G.multiplier (G.sole h) q w : ℝ) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  let s := 1 + 2 / (k : ℝ)
  let j := G.sole h
  change _ ≤ s * w.length - Real.logb 2 (G.multiplier j q w : ℝ)
  induction hw : w.length using Nat.strong_induction_on generalizing w q with
  | ind n ih =>
    have hwcast : (w.length : ℝ) = n := by exact_mod_cast hw
    by_cases hshort : w.length < k
    · rw [(bufferWord_short G hk C e code hs q w hshort).2.2, List.length_nil, Nat.cast_zero]
      let H := {G with start := q}
      have he := extensionBound_holds 1 (H.gale 1) (H.isGale zero_le_one) [] w
      simp only [Gambler.gale, sub_self, zero_mul, Real.rpow_zero, one_mul, List.nil_append,
        Real.rpow_natCast] at he
      have hunit : H.capital [] = 1 := by
        rw [show H.capital [] = G.multiplier j q [] from rebase_capital G h hcap q [],
          Gambler.multiplier]
      rw [show H.capital w = G.multiplier j q w from rebase_capital G h hcap q w, hunit,
        Rat.cast_one, mul_one] at he
      have hr : 0 < (G.multiplier j q w : ℝ) := by exact_mod_cast return_pos G hG j q w
      have hb : Real.logb 2 (G.multiplier j q w : ℝ) ≤ (w.length : ℝ) := by
        apply (Real.logb_le_iff_le_rpow h2 hr).mpr
        rw [Real.rpow_natCast]
        exact he
      have hs' : 1 ≤ s := by
        exact le_add_of_nonneg_right (div_nonneg (by norm_num) hkr.le)
      have hsw : (w.length : ℝ) ≤ s * (w.length : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg _) hs'
      rw [← hwcast]
      exact sub_nonneg.mpr (hb.trans hsw)
    · let a := w.take k
      let z := w.drop k
      have ha : a.length = k := by simp only [a,List.length_take,min_eq_left (le_of_not_gt hshort)]
      let u := tupleOfWord a ha
      have hu : List.ofFn u = a := tupleOfWord_word a ha
      have hjoin : a++z = w := List.take_append_drop k w
      have hlen : k + z.length = n := by
        rw [← hw, ← hjoin, List.length_append, ha]
      have hlt : z.length < n := by omega
      let q' := G.runFrom q a
      have hout : (C.outputFrom (e.symm (q,Compressor.emptyBuffer hk)) w).length =
          (code q u).length + (C.outputFrom (e.symm (q',Compressor.emptyBuffer hk)) z).length := by
        have hfull := bufferWord_complete G hk C e code hs q u
        rw [hu] at hfull
        rw [← hjoin, C.outputFrom_append]
        have hout' : C.outputFrom (e.symm (q,Compressor.emptyBuffer hk)) a = code q u :=
          congrArg Prod.fst hfull
        have hstate : C.endStateFrom (e.symm (q,Compressor.emptyBuffer hk)) a =
            e.symm (q',Compressor.emptyBuffer hk) := congrArg Prod.snd hfull
        rw [hout', hstate, List.length_append]
      have hfirst := code_cost_le G h hG hcap q u (code q u) (hl q u)
      rw [hu] at hfirst
      have htail := ih z.length hlt q' z rfl
      have hprod : (G.multiplier j q w : ℝ) =
          (G.multiplier j q a : ℝ) * (G.multiplier j q' z : ℝ) := by
        rw [← hjoin, Gambler.multiplier_append, Rat.cast_mul]
      have hma : (G.multiplier j q a : ℝ) ≠ 0 := by
        exact ne_of_gt (by exact_mod_cast return_pos G hG j q a)
      have hpositiveTail : (G.multiplier j q' z : ℝ) ≠ 0 := by
        exact ne_of_gt (by exact_mod_cast return_pos G hG j q' z)
      have hlenR : (n : ℝ) = k + z.length := by exact_mod_cast hlen.symm
      have hsk : s * (k : ℝ) = (k : ℝ) + 2 := by
        dsimp only [s]
        field_simp
      rw [hout, Nat.cast_add, hprod, Real.logb_mul hma hpositiveTail, hlenR, mul_add, hsk]
      linarith

open Classical in
/-- The buffered compressor attains the stated length bound on all inputs (DLLM 7.10). -/
theorem gamblerCompressorBound_holds : gamblerCompressorBoundStatement := by
  intro G k hk C h hG hcap ⟨e,code,hstart,_,hl,hs⟩ w
  have he : C.start = e.symm (G.start,Compressor.emptyBuffer hk) := e.eq_symm_apply.mpr hstart
  unfold Compressor.encode
  have hc : G.capital w = G.multiplier (G.sole h) G.start w := rebase_capital G h hcap G.start w
  rw [he, hc]
  exact bufferCode_output_bound G h hG hcap hk C e code hl hs G.start w

open Classical in
/-- In particular the same bound holds at complete block boundaries (DLLM 7.9). -/
theorem gamblerCompressorAligned_holds : gamblerCompressorAlignedStatement := by
  intro G k hk C h hG hcap hspec w _
  exact gamblerCompressorBound_holds G k hk C h hG hcap hspec w


end

end Agafonov.FSD
