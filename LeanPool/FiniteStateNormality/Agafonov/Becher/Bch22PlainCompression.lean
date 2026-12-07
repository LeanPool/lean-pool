/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Agafonov/Becher/Bch22PlainCompression.lean
module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import LeanPool.FiniteStateNormality.Agafonov.UniformFrequency
public import LeanPool.FiniteStateNormality.Agafonov.RealNormality
public import LeanPool.FiniteStateNormality.Agafonov.NivenEquivalence
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Normal streams and plain compression

Becher and Heiber, *Normal numbers and finite automata*, TCS 477
(2013), Section 3.1; Becher, Carton and Heiber, *Finite-state
independence*, Theory Comput. Syst. 62 (2018), Section 3.3 of the
paper-phase derivation.

Count short-output blocks witnessed on the given accepting run.
A collision of state/output records allows replacement of a block
without changing the subsequent accepting computation. The finite
word runner below preserves undefined transitions and appends outputs.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter Topology
open scoped ENNReal BigOperators

private abbrev PlainRecord {b : ℕ} (M : Transducer b 1) :=
  Fin M.size × List (Fin b)

private def plainRead {b : ℕ} (M : Transducer b 1)
    (r : Option (PlainRecord M)) (a : Fin b) : Option (PlainRecord M) :=
  r.bind fun v => (M.step v.1 (fun _ => a)).map fun s => (s.1, v.2 ++ s.2)

private def plainRun {b : ℕ} (M : Transducer b 1)
    (r : Option (PlainRecord M)) (u : List (Fin b)) : Option (PlainRecord M) :=
  u.foldl (plainRead M) r

private theorem plainRun_append {b : ℕ} (M : Transducer b 1)
    (r : Option (PlainRecord M)) (u v : List (Fin b)) :
    plainRun M r (u ++ v) = plainRun M (plainRun M r u) v :=
  List.foldl_append

private def recordPrepend {b : ℕ} {M : Transducer b 1}
    (w : List (Fin b)) (r : PlainRecord M) : PlainRecord M :=
  (r.1, w ++ r.2)

private theorem plainRead_prepend {b : ℕ} (M : Transducer b 1)
    (w : List (Fin b)) (r : Option (PlainRecord M)) (a : Fin b) :
    plainRead M (r.map (recordPrepend w)) a =
      (plainRead M r a).map (recordPrepend w) := by
  cases r with
  | none => rfl
  | some v =>
    cases h : M.step v.1 (fun _ => a) with
    | none => simp [plainRead, recordPrepend, h]
    | some s => simp [plainRead, recordPrepend, h, List.append_assoc]

private theorem plainRun_prepend {b : ℕ} (M : Transducer b 1)
    (w : List (Fin b)) (r : Option (PlainRecord M)) (u : List (Fin b)) :
    plainRun M (r.map (recordPrepend w)) u =
      (plainRun M r u).map (recordPrepend w) := by
  induction u generalizing r with
  | nil => rfl
  | cons a u ih =>
    change plainRun M (plainRead M (r.map (recordPrepend w)) a) u =
      (plainRun M (plainRead M r a) u).map (recordPrepend w)
    rw [plainRead_prepend, ih]

private theorem plainRun_accum {b : ℕ} (M : Transducer b 1)
    (p : Fin M.size) (w u : List (Fin b)) :
    plainRun M (some (p,w)) u =
      (plainRun M (some (p,[])) u).map (recordPrepend w) := by
  have h := plainRun_prepend M w (some (p,[])) u
  simpa only [Option.map_some, recordPrepend, List.append_nil] using h

private def recordConfig {b : ℕ} (M : Transducer b 1)
    (t : ℕ) (r : PlainRecord M) : Config M :=
  ⟨r.1, fun _ => t, r.2⟩

private theorem plain_step_config {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (t : ℕ) (r : PlainRecord M) :
    M.next (input1 x) (recordConfig M t r) =
      (plainRead M (some r) (x t)).map (recordConfig M (t+1)) := by
  change (M.step r.1 (fun _ => x t)).map (fun s =>
    (⟨s.1, fun j => if j ∈ M.mask r.1 then t+1 else t,
      r.2 ++ s.2⟩ : Config M)) = _
  cases h : M.step r.1 (fun _ => x t) with
  | none => simp [plainRead, h]
  | some s =>
    obtain ⟨i, hi⟩ := M.mask_nonempty r.1 (fun _ => x t) (by simp [h])
    have hall (j : Fin 1) : j ∈ M.mask r.1 := by
      have he : j=i := Subsingleton.elim _ _
      rw [he]
      exact hi
    simp [plainRead, h, hall, recordConfig]

/-- The unary machine consumes exactly one letter on each enabled
step; its configuration is the finite record at the read rank. -/
private theorem plain_run_config {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (t : ℕ) :
    M.config (input1 x) t =
      (plainRun M (some (M.start,[])) (prefixList x t)).map (recordConfig M t) := by
  induction t with
  | zero => simp [Transducer.config, Transducer.init, plainRun, recordConfig]
  | succ t ih =>
    have hs : prefixList (fun i => x (t+i)) 1 = [x t] := by
      simp [prefixList]
    rw [Transducer.config, ih, prefix_add, hs, plainRun_append]
    cases plainRun M (some (M.start,[])) (prefixList x t) with
    | none => rfl
    | some r => exact plain_step_config M x t r

private theorem plain_config_record {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (t : ℕ) (c : Config M)
    (hc : M.config (input1 x) t = some c) :
    plainRun M (some (M.start,[])) (prefixList x t) = some (c.state,c.out) ∧
      ∀ j, c.pos j = t := by
  have h := (plain_run_config M x t).symm.trans hc
  cases hr : plainRun M (some (M.start,[])) (prefixList x t) with
  | none =>
    rw [hr] at h
    cases h
  | some r =>
    have he : recordConfig M t r = c := by
      apply Option.some.inj
      calc
        some (recordConfig M t r) =
            (plainRun M (some (M.start,[])) (prefixList x t)).map (recordConfig M t) := by
            rw [hr]; rfl
        _ = some c := h
    subst c
    cases r with
    | mk p w =>
      refine ⟨?_, fun _ => rfl⟩
      rfl

private def plainCfg {b : ℕ} (M : Transducer b 1) (x : ℕ → Fin b)
    (h : M.Accepts (input1 x)) (t : ℕ) : Config M :=
  (M.config (input1 x) t).get (h.1 t)

private theorem plainCfg_spec {b : ℕ} (M : Transducer b 1) (x : ℕ → Fin b)
    (h : M.Accepts (input1 x)) (t : ℕ) :
    M.config (input1 x) t = some (plainCfg M x h t) :=
  Option.eq_some_of_isSome (h.1 t)

private theorem plainCfg_record {b : ℕ} (M : Transducer b 1) (x : ℕ → Fin b)
    (h : M.Accepts (input1 x)) (t : ℕ) :
    plainRun M (some (M.start,[])) (prefixList x t) =
      some ((plainCfg M x h t).state,(plainCfg M x h t).out) :=
  (plain_config_record M x t _ (plainCfg_spec M x h t)).1

private theorem plainCfg_pos {b : ℕ} (M : Transducer b 1) (x : ℕ → Fin b)
    (h : M.Accepts (input1 x)) (t : ℕ) (j : Fin 1) :
    (plainCfg M x h t).pos j = t :=
  (plain_config_record M x t _ (plainCfg_spec M x h t)).2 j

/-- A defined segment has a local output word which extends the
earlier output history. Its local run need not be defined on other
words. -/
private theorem plain_segment_record {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (t d : ℕ) (c e : Config M)
    (hc : M.config (input1 x) t = some c)
    (he : M.config (input1 x) (t + d) = some e) :
    ∃ w : List (Fin b),
      plainRun M (some (c.state,[])) (prefixList (fun i => x (t+i)) d) =
        some (e.state,w) ∧ e.out = c.out ++ w := by
  have h := (plain_config_record M x (t+d) e he).1
  rw [prefix_add, plainRun_append, (plain_config_record M x t c hc).1,
    plainRun_accum] at h
  cases hs : plainRun M (some (c.state,[])) (prefixList (fun i => x (t+i)) d) with
  | none =>
    rw [hs] at h
    cases h
  | some r =>
    have hr : recordPrepend c.out r = (e.state,e.out) := by
      apply Option.some.inj
      calc
        some (recordPrepend c.out r) =
            (plainRun M (some (c.state,[])) (prefixList (fun i => x (t+i)) d)).map
              (recordPrepend c.out) := by
            rw [hs]; rfl
        _ = _ := h
    have hp : r.1=e.state := congrArg Prod.fst hr
    have hw : c.out++r.2=e.out := congrArg Prod.snd hr
    refine ⟨r.2,?_,hw.symm⟩
    have h2 : (e.state,r.2) = r := Prod.ext hp.symm rfl
    rw [h2]

private theorem plain_output_extension {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) {s t : ℕ} (hst : s ≤ t) (c e : Config M)
    (hc : M.config (input1 x) s = some c)
    (he : M.config (input1 x) t = some e) :
    ∃ w, e.out = c.out ++ w := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hst
  obtain ⟨w,_,hw⟩ := plain_segment_record M x s d c e hc he
  exact ⟨w,hw⟩

private theorem plainCfg_output_mono {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (h : M.Accepts (input1 x)) :
    Monotone (fun t => (plainCfg M x h t).out.length) := by
  intro s t hst
  obtain ⟨w,hw⟩ := plain_output_extension M x hst _ _
    (plainCfg_spec M x h s) (plainCfg_spec M x h t)
  change (plainCfg M x h s).out.length ≤ (plainCfg M x h t).out.length
  rw [hw,List.length_append]
  omega

private theorem plain_history_lookup {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (h : M.Accepts (input1 x)) (s t i : ℕ)
    (hs : i < (plainCfg M x h s).out.length)
    (ht : i < (plainCfg M x h t).out.length) :
    (plainCfg M x h s).out[i]? = (plainCfg M x h t).out[i]? := by
  rcases le_total s t with hst | hts
  · obtain ⟨w,hw⟩ := plain_output_extension M x hst _ _
      (plainCfg_spec M x h s) (plainCfg_spec M x h t)
    rw [hw,List.getElem?_append_left hs]
  · obtain ⟨w,hw⟩ := plain_output_extension M x hts _ _
      (plainCfg_spec M x h t) (plainCfg_spec M x h s)
    rw [hw,List.getElem?_append_left ht]

/-- Every accepting run computes an infinite stream, by nested
unbounded output histories. -/
private theorem plain_output_exists {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (h : M.Accepts (input1 x)) :
    ∃ y, M.Computes (input1 x) y := by
  classical
  have hunb (i : ℕ) : ∃ t, i < (plainCfg M x h t).out.length := by
    obtain ⟨t,c,hc,hi⟩ := h.2.2 (i+1)
    have he := Option.some.inj (hc.symm.trans (plainCfg_spec M x h t))
    rw [he] at hi
    exact ⟨t,hi⟩
  choose t ht using hunb
  let y : ℕ → Fin b := fun i => (plainCfg M x h (t i)).out[i]'(ht i)
  refine ⟨y,h,?_⟩
  intro s c hc
  have he : plainCfg M x h s=c :=
    Option.some.inj ((plainCfg_spec M x h s).symm.trans hc)
  subst c
  apply List.ext_getElem?
  intro i
  rw [prefixList,List.getElem?_ofFn]
  by_cases hi : i < (plainCfg M x h s).out.length
  · rw [dite_eq_left hi]
    have H := plain_history_lookup M x h s (t i) i hi (ht i)
    rw [List.getElem?_eq_getElem (ht i)] at H
    exact H
  · rw [dite_eq_right hi]
    exact List.getElem?_eq_none (Nat.le_of_not_gt hi)

private theorem plain_config_none_add {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (s d : ℕ) (h : M.config (input1 x) s = none) :
    M.config (input1 x) (s+d) = none := by
  induction d with
  | zero => exact h
  | succ d ih =>
    simp [Transducer.config,ih]

private theorem plain_defined_before {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) {s t : ℕ} (hst : s ≤ t)
    (ht : (M.config (input1 x) t).isSome) :
    (M.config (input1 x) s).isSome := by
  cases h : M.config (input1 x) s with
  | some _c => rfl
  | none =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hst
    rw [plain_config_none_add M x s d h] at ht
    cases ht

/-- Eventual equality of complete configurations preserves both
acceptance and the computed infinite output. -/
private theorem plain_same_tail_computes {b : ℕ} (M : Transducer b 1)
    (x z y : ℕ → Fin b) (cut : ℕ)
    (hx : M.Computes (input1 x) y)
    (htail : ∀ t ≥ cut, M.config (input1 z) t = M.config (input1 x) t) :
    M.Computes (input1 z) y := by
  have h := hx.1
  have hall (t : ℕ) : (M.config (input1 z) t).isSome := by
    apply plain_defined_before M z (le_max_left t cut)
    rw [htail (max t cut) (le_max_right t cut)]
    exact h.1 _
  have hlate (t : ℕ) (ht : cut≤t) :
      M.config (input1 z) t=some (plainCfg M x h t) :=
    (htail t ht).trans (plainCfg_spec M x h t)
  refine ⟨⟨hall,?_,?_⟩,?_⟩
  · intro j N
    let t := max N cut
    exact ⟨t,plainCfg M x h t,hlate t (le_max_right N cut),
      (le_max_left N cut).trans (plainCfg_pos M x h t j).symm.le⟩
  · intro N
    obtain ⟨s,c,hc,hN⟩ := h.2.2 N
    have he : c=plainCfg M x h s :=
      Option.some.inj (hc.symm.trans (plainCfg_spec M x h s))
    rw [he] at hN
    exact ⟨max s cut,plainCfg M x h (max s cut),
      hlate _ (le_max_right s cut),
      hN.trans (plainCfg_output_mono M x h (le_max_left s cut))⟩
  · intro t c hc
    let s := max t cut
    have hs : t≤s := le_max_left t cut
    obtain ⟨w,hw⟩ := plain_output_extension M z hs c (plainCfg M x h s)
      hc (hlate s (le_max_right t cut))
    have H : c.out++w = prefixList y (c.out.length+w.length) := by
      rw [← List.length_append,← hw]
      exact hx.2 s _ (plainCfg_spec M x h s)
    have E := congrArg (List.take c.out.length) H
    change (c.out++w).take c.out.length =
      (prefixList y (c.out.length+w.length)).take c.out.length at E
    rw [List.take_left,prefix_add,List.take_left' (prefix_length y c.out.length)] at E
    exact E

private def plainBlock {b : ℕ} (x : ℕ → Fin b) (t L : ℕ) : Fin L → Fin b :=
  fun i => x (t+i.val)

private def replaceBlock {b L : ℕ} (x : ℕ → Fin b) (t : ℕ)
    (v : Fin L → Fin b) : ℕ → Fin b :=
  fun i => if h : (t ≤ i ∧ i < t+L) then v ⟨i-t,by omega⟩ else x i

private theorem replaceBlock_before {b L : ℕ} (x : ℕ → Fin b) (t : ℕ)
    (v : Fin L → Fin b) :
    prefixList (replaceBlock x t v) t = prefixList x t := by
  unfold prefixList
  apply congrArg (fun f : Fin t → Fin b => List.ofFn f)
  funext i
  unfold replaceBlock
  have hi := i.isLt
  rw [dite_eq_right (by omega : ¬ (t ≤ i.val ∧ i.val < t+L))]

private theorem replaceBlock_inside {b L : ℕ} (x : ℕ → Fin b) (t : ℕ)
    (v : Fin L → Fin b) (i : Fin L) :
    replaceBlock x t v (t+i.val) = v i := by
  have hi := i.isLt
  unfold replaceBlock
  rw [dite_eq_left (by omega : t≤t+i.val ∧ t+i.val<t+L)]
  apply congrArg v
  apply Fin.ext
  change t + i.val - t = i.val
  omega

private theorem replaceBlock_after {b L : ℕ} (x : ℕ → Fin b) (t : ℕ)
    (v : Fin L → Fin b) (i : ℕ) :
    replaceBlock x t v (t+L+i) = x (t+L+i) := by
  unfold replaceBlock
  rw [dite_eq_right (by omega : ¬ (t≤t+L+i ∧ t+L+i<t+L))]

/-- Equal local records on an actual accepting segment determine
the equal-length input block, by replay after block replacement. -/
private theorem plain_block_injective {b L : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (h : M.Accepts (input1 x)) (hM : OneToOne M)
    (t : ℕ) (v : Fin L → Fin b) (p : Fin M.size) (w : List (Fin b))
    (hu : plainRun M (some ((plainCfg M x h t).state, []))
      (List.ofFn (plainBlock x t L)) = some (p, w))
    (hv : plainRun M (some ((plainCfg M x h t).state, []))
      (List.ofFn v) = some (p, w)) :
    plainBlock x t L = v := by
  let z := replaceBlock x t v
  have hpre : prefixList z t=prefixList x t := replaceBlock_before x t v
  have hmid : prefixList (fun i => z (t+i)) L = List.ofFn v := by
    unfold prefixList
    apply congrArg (fun f : Fin L → Fin b => List.ofFn f)
    funext i
    exact replaceBlock_inside x t v i
  have hsame : plainRun M (some (M.start,[])) (prefixList z (t+L)) =
      plainRun M (some (M.start,[])) (prefixList x (t+L)) := by
    rw [prefix_add z t L,prefix_add x t L,hpre,hmid]
    change plainRun M (some (M.start,[])) (prefixList x t ++ List.ofFn v) =
      plainRun M (some (M.start,[])) (prefixList x t ++ List.ofFn (plainBlock x t L))
    rw [plainRun_append M _ _ (List.ofFn v),
      plainRun_append M _ _ (List.ofFn (plainBlock x t L)),plainCfg_record M x h t]
    rw [plainRun_accum M _ _ (List.ofFn v),
      plainRun_accum M _ _ (List.ofFn (plainBlock x t L)),hv,hu]
  have htail (s : ℕ) (hs : t+L≤s) :
      M.config (input1 z) s=M.config (input1 x) s := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hs
    have H : (fun i => z (t+L+i)) = fun i => x (t+L+i) :=
      funext (replaceBlock_after x t v)
    rw [plain_run_config M z,plain_run_config M x,
      prefix_add z (t+L) d,prefix_add x (t+L) d,H]
    rw [plainRun_append M _ (prefixList z (t+L)),
      plainRun_append M _ (prefixList x (t+L)),hsame]
  obtain ⟨y,hy⟩ := plain_output_exists M x h
  have hz := plain_same_tail_computes M x z y (t+L) hy htail
  have he := hM x z y hy hz
  funext i
  exact (congrFun he (t+i.val)).trans (replaceBlock_inside x t v i)

/-- The short words are indexed by their length and finite letter tuple. -/
private abbrev ShortWords (b K : ℕ) :=
  Σ j : Fin K, Fin j.val → Fin b

private def shortWordCode {b K : ℕ} (w : List (Fin b)) (h : w.length < K) :
    ShortWords b K :=
  ⟨⟨w.length,h⟩,fun i => w[i.val]'(i.isLt)⟩

private def shortWordDecode {b K : ℕ} (s : ShortWords b K) : List (Fin b) :=
  List.ofFn s.2

private theorem shortWord_decode {b K : ℕ} (w : List (Fin b)) (h : w.length < K) :
    shortWordDecode (shortWordCode w h) = w :=
  List.ofFn_getElem

/-- For an alphabet of size at least two, the total number of words
of length strictly less than K is at most b^K. -/
private theorem shortWord_card_le (b K : ℕ) (hb : 2 ≤ b) :
    Fintype.card (ShortWords b K) ≤ b^K := by
  change Fintype.card (Σ j : Fin K, Fin j.val → Fin b) ≤ b^K
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_fin]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [pow_succ]
    calc
      _ ≤ b^K+b^K := add_le_add ih le_rfl
      _ = b^K*2 := by omega
      _ ≤ b^K*b := Nat.mul_le_mul_left _ hb

private def plainBad {b : ℕ} (M : Transducer b 1) (x : ℕ → Fin b)
    (h : M.Accepts (input1 x)) (L K : ℕ) (u : Fin L → Fin b) : Prop :=
  ∃ (t : ℕ) (w : List (Fin b)), plainBlock x t L = u ∧
    plainRun M (some ((plainCfg M x h t).state,[])) (List.ofFn u) =
      some ((plainCfg M x h (t+L)).state,w) ∧ w.length<K

private noncomputable def plainBadSet {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (h : M.Accepts (input1 x)) (L K : ℕ) :
    Finset (Fin L → Fin b) := by
  classical
  exact Finset.univ.filter (plainBad M x h L K)

private theorem mem_plainBadSet {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (h : M.Accepts (input1 x)) (L K : ℕ)
    (u : Fin L → Fin b) :
    u ∈ plainBadSet M x h L K ↔ plainBad M x h L K u := by
  classical
  simp [plainBadSet]

/-- Every short-output block has an injective record consisting of
its initial state, terminal state, and emitted word. Only witnesses
from the accepting computation are used. -/
private theorem plain_bad_card {b : ℕ} (hb : 2 ≤ b) (M : Transducer b 1)
    (x : ℕ → Fin b) (h : M.Accepts (input1 x)) (hM : OneToOne M)
    (L K : ℕ) :
    (plainBadSet M x h L K).card ≤ M.size^2 * b^K := by
  classical
  let B := plainBadSet M x h L K
  have hB (u : B) :
      ∃ (t : ℕ) (w : List (Fin b)), plainBlock x t L = u.val ∧
        plainRun M (some ((plainCfg M x h t).state,[])) (List.ofFn u.val) =
          some ((plainCfg M x h (t+L)).state,w) ∧ w.length<K :=
    (mem_plainBadSet M x h L K u.val).mp u.property
  choose t w hu hrun hshort using hB
  let enc (u : B) : Fin M.size × Fin M.size × ShortWords b K :=
    ((plainCfg M x h (t u)).state,(plainCfg M x h (t u+L)).state,
      shortWordCode (w u) (hshort u))
  have hinj : Function.Injective enc := by
    intro u v he
    have hp : (plainCfg M x h (t u)).state=(plainCfg M x h (t v)).state :=
      congrArg Prod.fst he
    have hq : (plainCfg M x h (t u+L)).state=(plainCfg M x h (t v+L)).state :=
      congrArg (fun r : Fin M.size × Fin M.size × ShortWords b K => r.2.1) he
    have H := congrArg
      (fun r : Fin M.size × Fin M.size × ShortWords b K => shortWordDecode r.2.2) he
    change shortWordDecode (shortWordCode (w u) (hshort u)) =
      shortWordDecode (shortWordCode (w v) (hshort v)) at H
    rw [shortWord_decode,shortWord_decode] at H
    have hru := hrun u
    rw [← hu u] at hru
    have hrv := hrun v
    rw [← hp,← hq,← H] at hrv
    apply Subtype.ext
    exact (hu u).symm.trans
      (plain_block_injective M x h hM (t u) v.val
        (plainCfg M x h (t u+L)).state (w u) hru hrv)
  have hc := Fintype.card_le_of_injective enc hinj
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hc
  change B.card ≤ M.size^2*b^K
  calc
    B.card ≤ M.size*(M.size*Fintype.card (ShortWords b K)) := hc
    _ ≤ M.size*(M.size*b^K) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (shortWord_card_le b K hb))
    _ = _ := by ring

/-- The good-block observable takes the value one exactly outside
the finite set of short-output input words. -/
private noncomputable def plainGood {b L : ℕ} (B : Finset (Fin L → Fin b))
    (w : List (Fin b)) : ℝ :=
  if w ∈ B.image List.ofFn then 0 else 1

private theorem plainGood_ofFn {b L : ℕ} (B : Finset (Fin L → Fin b))
    (u : Fin L → Fin b) :
    plainGood B (List.ofFn u) = if u ∈ B then 0 else 1 := by
  have H : List.ofFn u ∈ B.image List.ofFn ↔ u ∈ B := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨v,hv,he⟩
      exact (List.ofFn_injective he) ▸ hv
    · intro hu
      exact ⟨u,hu,rfl⟩
  simp only [plainGood,H]

private theorem plainGood_sum {b L : ℕ} (B : Finset (Fin L → Fin b)) :
    (∑ u : Fin L → Fin b, plainGood B (List.ofFn u)) =
      (b : ℝ)^L - (B.card : ℝ) := by
  classical
  calc
    _ = ∑ u : Fin L → Fin b, (1 - (if u ∈ B then (1 : ℝ) else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [plainGood_ofFn]
      by_cases hu : u∈B <;> simp [hu]
    _ = _ := by
      rw [Finset.sum_sub_distrib,Fintype.sum_ite_mem]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
      rw [Fintype.card_pi_const,Fintype.card_fin,Nat.cast_pow]

/-- Aligned normality evaluates the good-block observable. -/
private theorem plainGood_average {b L : ℕ} (hb : 0 < b) (hL : 0 < L)
    (x : ℕ → Fin b) (hx : IsNormal x) (B : Finset (Fin L → Fin b)) :
    Tendsto
      (fun m : ℕ =>
        (∑ j ∈ Finset.range m, plainGood B (prefixList (fun i => x (j*L+i)) L)) /
          (m : ℝ))
      atTop (𝓝 (1 - (B.card : ℝ)/(b : ℝ)^L)) := by
  have hblock :=
    (isWeightedNormal_iff_blocking (LetterDistribution.uniform b hb) x).mp
      ((isWeightedNormal_uniform_iff hb x).mpr hx)
  have H := hblock.windowAverage_tendsto L hL (plainGood B)
  simp only [LetterDistribution.uniform_wordMass,List.length_ofFn] at H
  rw [← Finset.mul_sum,plainGood_sum] at H
  have hbR : (0 : ℝ)<b := by exact_mod_cast hb
  have hp : (b : ℝ)^L ≠ 0 := pow_ne_zero _ hbR.ne'
  have he : ((b : ℝ)^L)⁻¹*((b : ℝ)^L-(B.card : ℝ)) =
      1-(B.card : ℝ)/(b : ℝ)^L := by
    rw [mul_sub,inv_mul_cancel₀ hp,div_eq_mul_inv,mul_comm (B.card : ℝ)]
  rw [he] at H
  exact H

/-- Complete good blocks each emit at least K letters. Summing
their contributions gives the finite output bound. -/
private theorem plain_good_output_bound {b : ℕ} (M : Transducer b 1)
    (x : ℕ → Fin b) (h : M.Accepts (input1 x)) (L K m : ℕ) :
    (K : ℝ) *
      (∑ j ∈ Finset.range m,
        plainGood (plainBadSet M x h L K) (prefixList (fun i => x (j*L+i)) L))
      ≤ ((plainCfg M x h (m*L)).out.length : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨w,hr,hw⟩ := plain_segment_record M x (m*L) L
      (plainCfg M x h (m*L)) (plainCfg M x h (m*L+L))
      (plainCfg_spec M x h (m*L)) (plainCfg_spec M x h (m*L+L))
    let u := plainBlock x (m*L) L
    have he : prefixList (fun i => x (m*L+i)) L=List.ofFn u := rfl
    have hstep : (K : ℝ) *
        plainGood (plainBadSet M x h L K) (prefixList (fun i => x (m*L+i)) L)
        ≤ (w.length : ℝ) := by
      rw [he,plainGood_ofFn]
      by_cases hu : u∈plainBadSet M x h L K
      · simp [hu]
      · have hk : K≤w.length := by
          apply le_of_not_gt
          intro hh
          exact hu ((mem_plainBadSet M x h L K u).mpr
            ⟨m*L,w,rfl,hr,hh⟩)
        rw [ite_eq_right hu,mul_one]
        exact_mod_cast hk
    rw [Finset.sum_range_succ,Nat.succ_mul,hw,List.length_append,Nat.cast_add,mul_add]
    exact add_le_add ih hstep

/-- Choosing lengths (R+1)d and Rd makes the short-record proportion
arbitrarily small, using the exponential decay of b^(-d). -/
private theorem plain_small_bad_fraction {b : ℕ} (hb : 2 ≤ b)
    (M : Transducer b 1) (x : ℕ → Fin b) (h : M.Accepts (input1 x))
    (hM : OneToOne M) (R : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, 0<d ∧
      ((plainBadSet M x h ((R+1)*d) (R*d)).card : ℝ) /
        (b : ℝ)^((R+1)*d)<δ := by
  have hbR : (1 : ℝ)<b := by exact_mod_cast (show 1<b by omega)
  have hp : (0 : ℝ)<b := by linarith
  have hbi : (b : ℝ)⁻¹<1 := by
    rw [← one_div]
    apply (div_lt_iff₀ hp).mpr
    rwa [one_mul]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp.le) hbi
  have hlim : Tendsto (fun d : ℕ => (M.size : ℝ)^2*((b : ℝ)⁻¹)^d)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul ((M.size : ℝ)^2)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 δ hδ)
  let d := max N 1
  have hd : 0<d := by
    change 0<max N 1
    omega
  have hc : ((plainBadSet M x h ((R+1)*d) (R*d)).card : ℝ) ≤
      (M.size : ℝ)^2*(b : ℝ)^(R*d) := by
    exact_mod_cast plain_bad_card hb M x h hM ((R+1)*d) (R*d)
  refine ⟨d,hd,?_⟩
  calc
    _ ≤ (M.size : ℝ)^2*(b : ℝ)^(R*d)/(b : ℝ)^((R+1)*d) :=
      div_le_div_of_nonneg_right hc (pow_nonneg hp.le _)
    _ = (M.size : ℝ)^2*((b : ℝ)⁻¹)^d := by
      rw [Nat.add_mul,one_mul,pow_add,inv_pow]
      field_simp [hp.ne']
    _ < δ := hN d (le_max_left _ _)

/-- Every prescribed nonnegative rate strictly less than one is
eventually a lower bound at all physical read ranks, not just at
complete block boundaries. -/
private theorem plain_eventual_rate {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b)
    (hx : IsNormal x) (M : Transducer b 1) (hM : OneToOne M)
    (h : M.Accepts (input1 x)) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ᶠ t : ℕ in atTop, r*(t : ℝ) ≤ ((plainCfg M x h t).out.length : ℝ) := by
  let δ : ℝ := (1-r)/4
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hδsmall : δ≤1/4 := by dsimp [δ]; linarith
  obtain ⟨R,hR⟩ := exists_nat_one_div_lt hδ
  obtain ⟨d,hd,hsmall⟩ := plain_small_bad_fraction hb M x h hM R δ hδ
  let L := (R+1)*d
  let K := R*d
  let B := plainBadSet M x h L K
  have hL : 0<L := by dsimp [L]; positivity
  have hB : (B.card : ℝ)/(b : ℝ)^L<δ := hsmall
  have hmean := plainGood_average (by omega : 0<b) hL x hx B
  have hbelow : 1-2*δ < 1-(B.card : ℝ)/(b : ℝ)^L := by linarith
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hmean).1 _ hbelow)
  have hRp : 0<(R : ℝ)+1 := by positivity
  have hRfrac : 1-δ < (R : ℝ)/((R : ℝ)+1) := by
    apply (lt_div_iff₀ hRp).mpr
    have haux := (div_lt_iff₀ hRp).mp hR
    nlinarith
  have hfactor : 0<1-2*δ := by linarith
  let c : ℝ := (1-2*δ)*((R : ℝ)/((R : ℝ)+1))
  have hc : r<c := by
    have hbase : r<(1-2*δ)*(1-δ) := by
      dsimp [δ]
      nlinarith [sq_nonneg (1-r)]
    exact hbase.trans (mul_lt_mul_of_pos_left hRfrac hfactor)
  have hKc : (1-2*δ)*(K : ℝ)=c*(L : ℝ) := by
    simp only [K,L,c,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [hRp.ne']
  obtain ⟨m₀,hm₀⟩ := exists_nat_gt (r/(c-r))
  apply eventually_atTop.mpr
  refine ⟨max (max N 1) m₀ * L,?_⟩
  intro t ht
  let m := t/L
  have hm : max (max N 1) m₀≤m :=
    (Nat.le_div_iff_mul_le hL).mpr ht
  have hmN : N≤m := (le_max_left N 1).trans ((le_max_left _ m₀).trans hm)
  have hm1 : 1≤m := (le_max_right N 1).trans ((le_max_left _ m₀).trans hm)
  have hm₀le : m₀≤m := (le_max_right _ _).trans hm
  have hmR : 0<(m : ℝ) := by exact_mod_cast (show 0<m by omega)
  have hm₀R : (m₀ : ℝ)≤(m : ℝ) := by exact_mod_cast hm₀le
  have hmr : r<(c-r)*(m : ℝ) := by
    have H := (div_lt_iff₀ (sub_pos.mpr hc)).mp (hm₀.trans_le hm₀R)
    rwa [mul_comm] at H
  have hgood := (lt_div_iff₀ hmR).mp (hN m hmN)
  have hsum := plain_good_output_bound M x h L K m
  have hcomplete : c*((m : ℝ)*(L : ℝ)) ≤
      ((plainCfg M x h (m*L)).out.length : ℝ) := by
    calc
      _ = (K : ℝ)*((1-2*δ)*(m : ℝ)) := by
        calc
          _ = (c*(L : ℝ))*(m : ℝ) := by ring
          _ = _ := by rw [← hKc]; ring
      _ ≤ (K : ℝ) *
          (∑ j ∈ Finset.range m, plainGood B (prefixList (fun i => x (j*L+i)) L)) :=
        mul_le_mul_of_nonneg_left hgood.le (Nat.cast_nonneg K)
      _ ≤ _ := hsum
  have htlo : m*L≤t := Nat.div_mul_le_self t L
  have hthi : t<(m+1)*L :=
    (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self m)
  have hthiR : (t : ℝ) ≤ (((m+1)*L : ℕ) : ℝ) := by exact_mod_cast hthi.le
  have hmr' : r*((m : ℝ)+1)≤c*(m : ℝ) := by nlinarith
  calc
    r*(t : ℝ) ≤ r*(((m+1)*L : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hthiR hr
    _ = (r*((m : ℝ)+1))*(L : ℝ) := by push_cast; ring
    _ ≤ (c*(m : ℝ))*(L : ℝ) :=
      mul_le_mul_of_nonneg_right hmr' (Nat.cast_nonneg L)
    _ = c*((m : ℝ)*(L : ℝ)) := mul_assoc _ _ _
    _ ≤ ((plainCfg M x h (m*L)).out.length : ℝ) := hcomplete
    _ ≤ ((plainCfg M x h t).out.length : ℝ) := by
      have H : (plainCfg M x h (m*L)).out.length ≤ (plainCfg M x h t).out.length :=
        plainCfg_output_mono M x h htlo
      exact_mod_cast H

/-- A normal stream cannot be compressed by a one-to-one transducer accepting it. -/
theorem normal_ratio_ge_one {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : IsNormal x)
    (M : Transducer b 1) (hM : OneToOne M) (hacc : M.Accepts (input1 x)) :
    1 ≤ M.ratio Nat.one_pos (input1 x) := by
  apply le_of_not_gt
  intro hlt
  let z := M.ratio Nat.one_pos (input1 x)
  have hz : z<1 := hlt
  have hzfin : z≠∞ := ne_of_lt (hz.trans ENNReal.one_lt_top)
  have hzR : z.toReal<1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hzfin (ne_of_lt ENNReal.one_lt_top)).mpr hz
  let r := (z.toReal+1)/2
  have hr : 0≤r := by
    dsimp [r]
    positivity
  have hr' : r<1 := by dsimp [r]; linarith
  have hev := plain_eventual_rate hb x hx M hM hacc r hr hr'
  have hlim : ENNReal.ofReal r≤z := by
    change ENNReal.ofReal r≤M.ratio Nat.one_pos (input1 x)
    unfold Transducer.ratio
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev,eventually_ge_atTop (1 : ℕ)] with t ht htpos
    rw [plainCfg_spec M x hacc t]
    change ENNReal.ofReal r ≤ M.ratioAt (plainCfg M x hacc t) Nat.one_pos
    unfold Transducer.ratioAt
    rw [plainCfg_pos M x hacc t,ite_eq_right (by omega : t≠0)]
    have htR : 0<(t : ℝ) := by exact_mod_cast (show 0<t by omega)
    have H := ENNReal.ofReal_le_ofReal ((le_div_iff₀ htR).mpr ht)
    simpa only [ENNReal.ofReal_div_of_pos htR,ENNReal.ofReal_natCast] using H
  have hR := (ENNReal.ofReal_le_iff_le_toReal hzfin).mp hlim
  dsimp [r] at hR
  linarith

/-- Normality makes the plain infimal compression ratio exactly one. -/
theorem normal_rho_eq_one {b : ℕ} (hb : 2 ≤ b) (x : ℕ → Fin b) (hx : IsNormal x) :
    rho x = 1 := by
  apply le_antisymm (rho_le_one x)
  unfold rho
  exact le_iInf fun M => le_iInf fun hM => le_iInf fun hacc =>
    normal_ratio_ge_one hb x hx M hM hacc

end Agafonov.Becher
