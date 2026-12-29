/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadPruneLiteDefs
public import LeanPool.SunFourSquareCubic.A273568QuadCoverage
public import LeanPool.SunFourSquareCubic.A273568QuadPrune

/-! # Quad Prune Lite Proof -/

@[expose] public section

namespace Sun273568.Quad.Lite
open Geo Mark OddGrid Sun273568.Field Lines Sun273568.Quad


lemma pairIdx_lt {a b W : Nat} (hab : a < b) (hb : b < W) :
    pairIdx a b < W * (W - 1) / 2 := by
  unfold pairIdx
  have h1 : b * (b - 1) / 2 + b = (b + 1) * b / 2 := by
    have hmul : (b + 1) * b = b * (b - 1) + 2 * b := by
      cases b with
      | zero => omega
      | succ n => simp [Nat.add_mul, Nat.mul_add]; ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have h2 : (b + 1) * b ≤ W * (W - 1) := by
    have hle1 : b + 1 ≤ W := by omega
    have hle2 : b ≤ W - 1 := by omega
    exact Nat.mul_le_mul hle1 hle2
  have h3 : (b + 1) * b / 2 ≤ W * (W - 1) / 2 := Nat.div_le_div_right h2
  omega

lemma pairIdx_inj {a1 b1 a2 b2 : Nat} (h1 : a1 < b1) (h2 : a2 < b2)
    (heq : pairIdx a1 b1 = pairIdx a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hlt : ∀ {u1 v1 u2 v2 : Nat}, u1 < v1 → v1 < v2 → pairIdx u1 v1 < pairIdx u2 v2 := by
    intro u1 v1 u2 v2 hu hv
    have hp := pairIdx_lt hu hv
    unfold pairIdx at hp ⊢
    omega
  rcases Nat.lt_trichotomy b1 b2 with h | rfl | h
  · exact absurd heq (Nat.ne_of_lt (hlt h1 h))
  · unfold pairIdx at heq; exact ⟨by omega, rfl⟩
  · exact absurd heq.symm (Nat.ne_of_lt (hlt h2 h))

lemma bitPos_inj {Q d1 c1 f1 e1 d2 c2 f2 e2 : Nat}
    (hd1 : d1 < c1) (hf1 : f1 < e1) (he1 : e1 < Q)
    (hd2 : d2 < c2) (hf2 : f2 < e2) (he2 : e2 < Q)
    (heq : bitPos Q d1 c1 f1 e1 = bitPos Q d2 c2 f2 e2) :
    d1 = d2 ∧ c1 = c2 ∧ f1 = f2 ∧ e1 = e2 := by
  have hq1 : pairIdx f1 e1 < qPairs Q := pairIdx_lt hf1 he1
  have hq2 : pairIdx f2 e2 < qPairs Q := pairIdx_lt hf2 he2
  unfold bitPos at heq
  have hp : pairIdx d1 c1 = pairIdx d2 c2 := by
    rcases Nat.lt_trichotomy (pairIdx d1 c1) (pairIdx d2 c2) with h | h | h
    · have : qPairs Q * (pairIdx d1 c1 + 1) ≤ qPairs Q * pairIdx d2 c2 :=
        Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this; omega
    · exact h
    · have : qPairs Q * (pairIdx d2 c2 + 1) ≤ qPairs Q * pairIdx d1 c1 :=
        Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this; omega
  have hfe : pairIdx f1 e1 = pairIdx f2 e2 := by rw [hp] at heq; omega
  obtain ⟨rfl, rfl⟩ := pairIdx_inj hd1 hd2 hp
  obtain ⟨rfl, rfl⟩ := pairIdx_inj hf1 hf2 hfe
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- Decode the representative and four direction indices into a label. -/
def stateLabel (q : Nat) (D E : List Vec) (ix t d c f e : Nat) : Label :=
  ⟨repAt ix, auxLines q (dir3At (t % 4)) (dir5At (t / 4)) (dirAt E f) (dirAt E e),
    dirAt D d, dirAt D c⟩

/-- Decode the indices into the prime-tagged directions of a quadruple. -/
def stateBundle (p q : Nat) (D E : List Vec) (t d c f e : Nat) : Bundle :=
  [(p, dirAt D d), (p, dirAt D c),
   (3, dir3At (t % 4)), (5, dir5At (t / 4)),
   (q, dirAt E e), (q, dirAt E f)]

/-- The pruning invariant for the unrepresented four-prime positions. -/
def SafeQuad (F : Family) (p q : Nat) (D E : List Vec) (L : QuadLayer) : Prop :=
  ∀ ix < 12, ∀ t < 24, ∀ d c, d < c → c < D.length → ∀ f e, f < e → e < E.length →
    LiveAt L ix t E.length d c f e = false →
    Banned F (repAt ix) (stateBundle p q D E t d c f e)

lemma repAt_mem {ix : Nat} (h : ix < 12) : repAt ix ∈ book0.reps := by
  have hl : ix < book0.reps.length := h
  rw [repAt, List.getElem?_eq_getElem hl, Option.getD_some]
  exact List.getElem_mem hl

lemma dirAt_mem {D : List Vec} {i : Nat} (h : i < D.length) : dirAt D i ∈ D := by
  rw [dirAt, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

lemma dir3At_mem {a : Nat} (h : a < 4) : dir3At a ∈ dirs3 := dirAt_mem h
lemma dir5At_mem {b : Nat} (h : b < 6) : dir5At b ∈ dirs5 := dirAt_mem h

lemma idxOf_dirAt {D : List Vec} (ho : Increasing D) {i : Nat} (hi : i < D.length) :
    D.idxOf (dirAt D i) = i := by
  have hnd : D.Nodup := List.Pairwise.imp (fun {a b} h => by intro he; subst he; omega) ho
  rw [dirAt, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hnd.idxOf_getElem i hi

lemma sublist_of_lt_aux : ∀ (D : List Vec) (i j : Nat) (hij : i < j) (hj : j < D.length),
    [D[i]'(Nat.lt_trans hij hj), D[j]'hj].Sublist D
  | [], _, _, _, hj => by simp at hj
  | a :: l, 0, j + 1, _, hj => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    exact List.Sublist.cons_cons a (List.singleton_sublist.mpr (List.getElem_mem _))
  | a :: l, i + 1, j + 1, hij, hj => by
    simp only [List.getElem_cons_succ]
    exact List.Sublist.cons a (sublist_of_lt_aux l i j (by omega) (by simpa using hj))

lemma sublist_of_lt {D : List Vec} {i j : Nat} (hij : i < j) (hj : j < D.length) :
    [dirAt D i, dirAt D j].Sublist D := by
  have hi : i < D.length := Nat.lt_trans hij hj
  rw [dirAt, dirAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some, Option.getD_some]
  exact sublist_of_lt_aux D i j hij hj

lemma idxOf_dir3At {a : Nat} (ha : a < 4) : dirs3.idxOf (dir3At a) = a := by
  have h : Increasing dirs3 := by unfold Increasing; decide +kernel
  exact idxOf_dirAt h ha

lemma idxOf_dir5At {b : Nat} (hb : b < 6) : dirs5.idxOf (dir5At b) = b := by
  have h : Increasing dirs5 := by unfold Increasing; decide +kernel
  exact idxOf_dirAt h hb

theorem initialSafe {F : Family} {p q : Nat} {D E : List Vec}
    {B : Vec → Exceptions} {L0 : QuadLayer}
    (hs : Shape F p q D E)
    (faces : ∀ x ∈ book0.reps, Six p q D E x (B x))
    (hinit : checkInitial D.length E.length B L0 = true) :
    SafeQuad F p q D E L0 := by
  intro ix hix t ht d c hdc hc f e hfe he hlive
  have hrow := List.all_eq_true.mp hinit ix (List.mem_range.mpr hix)
  have hu : dir3At (t % 4) ∈ dirs3 := dir3At_mem (by omega)
  have hv : dir5At (t / 4) ∈ dirs5 := dir5At_mem (by omega)
  have hdf : [dirAt D d, dirAt D c].Sublist D := sublist_of_lt hdc hc
  have hfe' : [dirAt E f, dirAt E e].Sublist E := sublist_of_lt hfe he
  have hnotEx : ¬ Exceptional D E (B (repAt ix)) (dir3At (t % 4)) (dir5At (t / 4))
      (dirAt D d) (dirAt D c) (dirAt E f) (dirAt E e) := by
    intro hex
    unfold Exceptional at hex
    rw [idxOf_dir3At (by omega), idxOf_dir5At (by omega),
      idxOf_dirAt hs.ordD (Nat.lt_trans hdc hc), idxOf_dirAt hs.ordD hc,
      idxOf_dirAt hs.ordE (Nat.lt_trans hfe he), idxOf_dirAt hs.ordE he] at hex
    have ha0 : c - d - 1 < D.length - 1 := by omega
    have hb0 : e - f - 1 < E.length - 1 := by omega
    have h1 := List.all_eq_true.mp hrow (c - d - 1) (List.mem_range.mpr ha0)
    have h2 := List.all_eq_true.mp h1 (e - f - 1) (List.mem_range.mpr hb0)
    rw [show c - d - 1 + 1 = c - d by omega, show e - f - 1 + 1 = e - f by omega] at h2
    have h3 := List.all_eq_true.mp h2 _ hex
    have hraw : raw D E (t % 4) (t / 4) (dirAt D d) (dirAt E f) =
        (24 * D.length) * f + (24 * d + t) := by
      unfold raw
      rw [idxOf_dirAt hs.ordD (Nat.lt_trans hdc hc), idxOf_dirAt hs.ordE (Nat.lt_trans hfe he)]
      have ht' : 4 * (t / 4) + t % 4 = t := by omega
      rw [ht']
    rw [hraw] at h3
    have hmod24 : ((24 * D.length) * f + (24 * d + t)) % 24 = t := by
      have : (24 * D.length) * f + (24 * d + t) = 24 * (D.length * f + d) + t := by ring
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have hdiv24modP : (((24 * D.length) * f + (24 * d + t)) / 24) % D.length = d := by
      have : (24 * D.length) * f + (24 * d + t) = 24 * (D.length * f + d) + t := by ring
      rw [this, Nat.mul_add_div (by decide : 0 < 24), Nat.div_eq_of_lt ht, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_trans hdc hc)]
    have hdiv24P : ((24 * D.length) * f + (24 * d + t)) / (24 * D.length) = f := by
      have hpos : 0 < 24 * D.length := by omega
      have hrem : 24 * d + t < 24 * D.length := by omega
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hrem, Nat.add_zero]
    simp only [hmod24, hdiv24modP, hdiv24P, show d + (c - d) = c by omega,
      show f + (e - f) = e by omega, Bool.and_eq_true] at h3
    rw [hlive] at h3
    exact Bool.false_ne_true h3.2
  have hr := eliminate hs (faces (repAt ix) (repAt_mem hix)) hu hv hdf hfe' hnotEx
  have hban := bans.mpr hr
  simpa only [bundle, hs.primary, stateBundle, auxLines] using hban

/-! ### Pre-verified Move Table Soundness -/
lemma pushed_mono {q : Int} {M : Mat} {a b : Int × Vec} {L : Bundle}
    (hp : pushed q M [b] a = true) (hmem : b ∈ L) : pushed q M L a = true := by
  simp only [pushed, Bool.and_eq_true, List.any_eq_true, List.mem_cons, List.not_mem_nil,
    or_false] at hp ⊢
  obtain ⟨h1, c, rfl, h2⟩ := hp
  exact ⟨h1, c, hmem, h2⟩

lemma checkImg_spec {q : Int} {M : Mat} {r : Int} {Dr : List Vec} {bits packed u : Nat}
    (hc : checkImg q M r Dr bits packed = true) (hu : u < Dr.length) :
    unpackImg bits packed u < Dr.length ∧
    pushed q M [(r, dirAt Dr u)] (r, dirAt Dr (unpackImg bits packed u)) = true := by
  have h := List.all_eq_true.mp hc u (List.mem_range.mpr hu)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

lemma checkInjectiveGo_not_in {bits packed : Nat} :
    ∀ n u mask, checkInjectiveGo bits packed n u mask = true →
    ∀ w, u ≤ w → w < u + n → mask.testBit (unpackImg bits packed w) = false
  | 0, _, _, _, _, h1, h2 => by omega
  | n + 1, u, mask, h, w, h1, h2 => by
    simp only [checkInjectiveGo, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · have ih := checkInjectiveGo_not_in n (u + 1) (mask ||| (1 <<< unpackImg bits packed u))
        h.2 w (by omega) (by omega)
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at ih
      exact ih.1

lemma checkInjectiveGo_inj {bits packed : Nat} :
    ∀ n u mask, checkInjectiveGo bits packed n u mask = true →
    ∀ i j, u ≤ i → i < j → j < u + n → unpackImg bits packed i ≠ unpackImg bits packed j
  | 0, _, _, _, _, _, _, _, h3 => by omega
  | n + 1, u, mask, h, i, j, h1, h2, h3 => by
    simp only [checkInjectiveGo, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have hni := checkInjectiveGo_not_in n (u + 1) (mask ||| (1 <<< unpackImg bits packed u))
        h.2 j (by omega) (by omega)
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hni
      exact hni.2
    · exact checkInjectiveGo_inj n (u + 1) _ h.2 i j (by omega) h2 (by omega)

lemma checkInjective_spec {len bits packed u v : Nat}
    (hi : checkInjective len bits packed = true) (hu : u < len) (hv : v < len) (hne : u ≠ v) :
    unpackImg bits packed u ≠ unpackImg bits packed v := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact checkInjectiveGo_inj len 0 0 hi u v (Nat.zero_le _) h (by omega)
  · exact Ne.symm (checkInjectiveGo_inj len 0 0 hi v u (Nat.zero_le _) h (by omega))

lemma sortPair_min_max {a b : Nat} (hne : a ≠ b) :
    sortPair a b = pairIdx (min a b) (max a b) := by
  unfold sortPair
  by_cases h : a < b
  · rw [ite_eq_left h, Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]
  · have h' : b < a := by omega
    rw [ite_eq_right h, Nat.min_eq_right (Nat.le_of_lt h'), Nat.max_eq_left (Nat.le_of_lt h')]

lemma mem_pair_min_max {D : List Vec} {a b : Nat} (u : Nat)
    (hu : u = min a b ∨ u = max a b) : dirAt D u = dirAt D a ∨ dirAt D u = dirAt D b := by
  rcases hu with rfl | rfl
  · by_cases h : a ≤ b
    · left; rw [Nat.min_eq_left h]
    · right; rw [Nat.min_eq_right (by omega)]
  · by_cases h : a ≤ b
    · right; rw [Nat.max_eq_right h]
    · left; rw [Nat.max_eq_left (by omega)]

lemma min_lt_max {a b : Nat} (hne : a ≠ b) : min a b < max a b := by omega
lemma max_lt {a b W : Nat} (ha : a < W) (hb : b < W) : max a b < W := by omega

lemma dvd_mod_3 {F : Family} {p q : Nat} {D E : List Vec} (hs : Shape F p q D E) :
    (3 : Int) ∣ modulus F := by rw [hs.denom]; exact ⟨5 * (p : Int) * q, by ring⟩
lemma dvd_mod_5 {F : Family} {p q : Nat} {D E : List Vec} (hs : Shape F p q D E) :
    (5 : Int) ∣ modulus F := by rw [hs.denom]; exact ⟨3 * (p : Int) * q, by ring⟩
lemma dvd_mod_p {F : Family} {p q : Nat} {D E : List Vec} (hs : Shape F p q D E) :
    (p : Int) ∣ modulus F := by rw [hs.denom]; exact ⟨15 * (q : Int), by ring⟩
lemma dvd_mod_q {F : Family} {p q : Nat} {D E : List Vec} (hs : Shape F p q D E) :
    (q : Int) ∣ modulus F := by rw [hs.denom]; exact ⟨15 * (p : Int), by ring⟩

lemma spec_p {F : Family} {p q : Nat} {D E : List Vec} (hs : Shape F p q D E) :
    (p, true) ∈ Projective.spec F := by
  rw [Projective.spec, hs.primary]; exact List.mem_cons_self

lemma spec_q {F : Family} {p q : Nat} {D E : List Vec} (hs : Shape F p q D E) :
    (q, true) ∈ Projective.spec F := by
  obtain ⟨s, ho⟩ := hs.others
  rw [Projective.spec, ho]
  simp

private theorem canCut_bounds {P Q : Nat} {mt : MoveTable} {Lold : QuadLayer}
    {ix t d c f e kind : Nat} (hcut : canCut P Q mt Lold ix t d c f e kind = true) :
    d < c ∧ c < P ∧ f < e ∧ e < Q := by
  unfold canCut at hcut
  split at hcut
  · contradiction
  · next h =>
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
      not_not] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem validMove_of_table {p q : Nat} {D E : List Vec} {mt : MoveTable}
    {ix : Nat} (hmt : validMoveTable p q D E mt = true) (hix : ix < 12)
    (k l : Nat) (hk : k < 4) (hl : l < (dirsOf D E k).length) :
    validMove p q D E ix k l (mt.get 11 (ix * 128 + k * 32 + l)) = true := by
  have h1 := List.all_eq_true.mp hmt ix (List.mem_range.mpr hix)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  exact List.all_eq_true.mp h2 l (List.mem_range.mpr hl)

private theorem not_cut_bounds_failure {P Q d c f e : Nat}
    (hbounds : d < c ∧ c < P ∧ f < e ∧ e < Q) :
    ¬ !(d < c && c < P && f < e && e < Q) := by
  obtain ⟨hdc, hc, hfe, he⟩ := hbounds
  simp [hdc, hc, hfe, he]

private theorem canCut_sound_three {F : Family} {p q : Nat} {D E : List Vec}
    {mt : MoveTable} {Lold : QuadLayer}
    (hs : Shape F p q D E)
    (hmt : validMoveTable p q D E mt = true)
    (hsafe : SafeQuad F p q D E Lold)
    {ix t d c f e : Nat}
    (hix : ix < 12) (ht : t < 24)
    (hcut : canCut D.length E.length mt Lold ix t d c f e 0 = true) :
    Banned F (repAt ix) (stateBundle p q D E t d c f e) := by
  have hbounds := canCut_bounds hcut
  unfold canCut at hcut
  rw [ite_eq_right (not_cut_bounds_failure hbounds)] at hcut
  obtain ⟨hdc, hc, hfe, he⟩ := hbounds
  have hd : d < D.length := Nat.lt_trans hdc hc
  have hf : f < E.length := Nat.lt_trans hfe he
  have ha : t % 4 < 4 := by omega
  have hb : t / 4 < 6 := by omega
  simp only [beq_self_eq_true, ↓reduceIte] at hcut
  set m := mt.get 11 (ix * 128 + t % 4)
  have hvm : validMove p q D E ix 0 (t % 4) m = true :=
    validMove_of_table hmt hix 0 (t % 4) (by decide) (show t % 4 < dirs3.length from ha)
  simp only [validMove, primeOf, dirsOf,
    beq_self_eq_true, Bool.true_or, Bool.false_or, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq,
    show (0 == 1) = false from rfl, show (0 == 2) = false from rfl,
    show (0 == 3) = false from rfl] at hvm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, hbIdx⟩, horth⟩, hal1⟩, hal2⟩, hal3⟩, hx11⟩, h2⟩, hbc⟩, hi1⟩, hi2,
    hinj2⟩, hi3, hinj3⟩ := hvm
  have h3len : dirs3.length = 4 := rfl
  have hbIdx4 : m.bIdx < 4 := by omega
  obtain ⟨hb'lt, hpush5⟩ := checkImg_spec hi1 hb
  obtain ⟨hd'lt, hpushD1⟩ := checkImg_spec hi2 hd
  obtain ⟨hc'lt, hpushD2⟩ := checkImg_spec hi2 hc
  obtain ⟨hf'lt, hpushE1⟩ := checkImg_spec hi3 hf
  obtain ⟨he'lt, hpushE2⟩ := checkImg_spec hi3 he
  have hneDC : unpackImg 5 m.img2 d ≠ unpackImg 5 m.img2 c :=
    checkInjective_spec hinj2 hd hc (Nat.ne_of_lt hdc)
  have hneFE : unpackImg 5 m.img3 f ≠ unpackImg 5 m.img3 e :=
    checkInjective_spec hinj3 hf he (Nat.ne_of_lt hfe)
  set b' := unpackImg 3 m.img1 (t / 4)
  set d' := unpackImg 5 m.img2 d
  set c' := unpackImg 5 m.img2 c
  set f' := unpackImg 5 m.img3 f
  set e' := unpackImg 5 m.img3 e
  have hb'6 : b' < 6 := hb'lt
  have ht' : b' * 4 + m.bIdx < 24 := by omega
  have ht'mod : (b' * 4 + m.bIdx) % 4 = m.bIdx := by omega
  have ht'div : (b' * 4 + m.bIdx) / 4 = b' := by omega
  have hlive : LiveAt Lold m.yIdx (b' * 4 + m.bIdx) E.length
      (min d' c') (max d' c') (min f' e') (max f' e') = false := by
    unfold LiveAt bitPos
    rw [← sortPair_min_max hneDC, ← sortPair_min_max hneFE]
    simpa only [Bool.not_eq_true', b', d', c', f', e', unpackImg] using hcut
  have hdst := hsafe m.yIdx hy (b' * 4 + m.bIdx) ht'
    (min d' c') (max d' c') (min_lt_max hneDC) (max_lt hd'lt hc'lt)
    (min f' e') (max f' e') (min_lt_max hneFE) (max_lt hf'lt he'lt) hlive
  let K : Bundle := [(5, dir5At b'), (p, dirAt D d'), (p, dirAt D c'), (q, dirAt E e'), (q,
    dirAt E f')]
  have hjump : jump (modulus F) 3 (repAt ix) (repAt m.yIdx) (stateBundle p q D E t d c f e) K
      (dir3At (t % 4)) (dir3At m.bIdx) m.c m.mat = true := by
    unfold jump
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq,
      List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, dvd_mod_3 hs⟩, horth⟩, by simp [stateBundle]⟩,
      hal1⟩, hal2⟩, hal3⟩, hx11⟩, h2⟩, hbc⟩, ?_⟩
    intro a ha'
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨dvd_mod_5 hs, pushed_mono hpush5 (by simp [stateBundle, dir5At, dirAt])⟩
    · exact ⟨dvd_mod_p hs, pushed_mono hpushD1 (by simp [stateBundle])⟩
    · exact ⟨dvd_mod_p hs, pushed_mono hpushD2 (by simp [stateBundle])⟩
    · exact ⟨dvd_mod_q hs, pushed_mono hpushE2 (by simp [stateBundle])⟩
    · exact ⟨dvd_mod_q hs, pushed_mono hpushE1 (by simp [stateBundle])⟩
  apply propagate hjump
  apply Lines.extend hdst
  intro a ha'
  simp only [stateBundle, ht'mod, ht'div, List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases mem_pair_min_max (D := D) (min d' c') (.inl rfl) with h | h <;> simp [K, h]
  · rcases mem_pair_min_max (D := D) (max d' c') (.inr rfl) with h | h <;> simp [K, h]
  · simp [K]
  · simp [K]
  · rcases mem_pair_min_max (D := E) (max f' e') (.inr rfl) with h | h <;> simp [K, h]
  · rcases mem_pair_min_max (D := E) (min f' e') (.inl rfl) with h | h <;> simp [K, h]

private theorem canCut_sound_five {F : Family} {p q : Nat} {D E : List Vec}
    {mt : MoveTable} {Lold : QuadLayer}
    (hs : Shape F p q D E)
    (hmt : validMoveTable p q D E mt = true)
    (hsafe : SafeQuad F p q D E Lold)
    {ix t d c f e : Nat}
    (hix : ix < 12) (ht : t < 24)
    (hcut : canCut D.length E.length mt Lold ix t d c f e 1 = true) :
    Banned F (repAt ix) (stateBundle p q D E t d c f e) := by
  have hbounds := canCut_bounds hcut
  unfold canCut at hcut
  rw [ite_eq_right (not_cut_bounds_failure hbounds)] at hcut
  obtain ⟨hdc, hc, hfe, he⟩ := hbounds
  have hd : d < D.length := Nat.lt_trans hdc hc
  have hf : f < E.length := Nat.lt_trans hfe he
  have ha : t % 4 < 4 := by omega
  have hb : t / 4 < 6 := by omega
  rw [ite_eq_right (by decide : ¬ ((1 : Nat) == 0))] at hcut
  simp only [beq_self_eq_true, ↓reduceIte] at hcut
  set m := mt.get 11 (ix * 128 + 32 + t / 4)
  have hvm : validMove p q D E ix 1 (t / 4) m = true :=
    validMove_of_table hmt hix 1 (t / 4) (by decide) (show t / 4 < dirs5.length from hb)
  simp only [validMove, primeOf, dirsOf,
    beq_self_eq_true, Bool.true_or, Bool.false_or, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq,
    show (1 == 0) = false from rfl, show (1 == 2) = false from rfl,
    show (1 == 3) = false from rfl] at hvm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, hbIdx⟩, horth⟩, hal1⟩, hal2⟩, hal3⟩, hx11⟩, h2⟩, hbc⟩, hi0⟩, hi2,
    hinj2⟩, hi3, hinj3⟩ := hvm
  have h5len : dirs5.length = 6 := rfl
  have hbIdx6 : m.bIdx < 6 := by omega
  obtain ⟨ha'lt, hpush3⟩ := checkImg_spec hi0 ha
  obtain ⟨hd'lt, hpushD1⟩ := checkImg_spec hi2 hd
  obtain ⟨hc'lt, hpushD2⟩ := checkImg_spec hi2 hc
  obtain ⟨hf'lt, hpushE1⟩ := checkImg_spec hi3 hf
  obtain ⟨he'lt, hpushE2⟩ := checkImg_spec hi3 he
  have hneDC : unpackImg 5 m.img2 d ≠ unpackImg 5 m.img2 c :=
    checkInjective_spec hinj2 hd hc (Nat.ne_of_lt hdc)
  have hneFE : unpackImg 5 m.img3 f ≠ unpackImg 5 m.img3 e :=
    checkInjective_spec hinj3 hf he (Nat.ne_of_lt hfe)
  set a' := unpackImg 2 m.img0 (t % 4)
  set d' := unpackImg 5 m.img2 d
  set c' := unpackImg 5 m.img2 c
  set f' := unpackImg 5 m.img3 f
  set e' := unpackImg 5 m.img3 e
  have ha'4 : a' < 4 := ha'lt
  have ht' : m.bIdx * 4 + a' < 24 := by omega
  have ht'mod : (m.bIdx * 4 + a') % 4 = a' := by omega
  have ht'div : (m.bIdx * 4 + a') / 4 = m.bIdx := by omega
  have hlive : LiveAt Lold m.yIdx (m.bIdx * 4 + a') E.length
      (min d' c') (max d' c') (min f' e') (max f' e') = false := by
    unfold LiveAt bitPos
    rw [← sortPair_min_max hneDC, ← sortPair_min_max hneFE]
    simpa only [Bool.not_eq_true', a', d', c', f', e', unpackImg] using hcut
  have hdst := hsafe m.yIdx hy (m.bIdx * 4 + a') ht'
    (min d' c') (max d' c') (min_lt_max hneDC) (max_lt hd'lt hc'lt)
    (min f' e') (max f' e') (min_lt_max hneFE) (max_lt hf'lt he'lt) hlive
  let K : Bundle := [(3, dir3At a'), (p, dirAt D d'), (p, dirAt D c'), (q, dirAt E e'), (q,
    dirAt E f')]
  have hjump : jump (modulus F) 5 (repAt ix) (repAt m.yIdx) (stateBundle p q D E t d c f e) K
      (dir5At (t / 4)) (dir5At m.bIdx) m.c m.mat = true := by
    unfold jump
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq,
      List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by decide, dvd_mod_5 hs⟩, horth⟩, by simp [stateBundle]⟩,
      hal1⟩, hal2⟩, hal3⟩, hx11⟩, h2⟩, hbc⟩, ?_⟩
    intro a ha'
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl | rfl
    · exact ⟨dvd_mod_3 hs, pushed_mono hpush3 (by simp [stateBundle, dir3At, dirAt])⟩
    · exact ⟨dvd_mod_p hs, pushed_mono hpushD1 (by simp [stateBundle])⟩
    · exact ⟨dvd_mod_p hs, pushed_mono hpushD2 (by simp [stateBundle])⟩
    · exact ⟨dvd_mod_q hs, pushed_mono hpushE2 (by simp [stateBundle])⟩
    · exact ⟨dvd_mod_q hs, pushed_mono hpushE1 (by simp [stateBundle])⟩
  apply propagate hjump
  apply Lines.extend hdst
  intro a ha'
  simp only [stateBundle, ht'mod, ht'div, List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases mem_pair_min_max (D := D) (min d' c') (.inl rfl) with h | h <;> simp [K, h]
  · rcases mem_pair_min_max (D := D) (max d' c') (.inr rfl) with h | h <;> simp [K, h]
  · simp [K]
  · simp [K]
  · rcases mem_pair_min_max (D := E) (max f' e') (.inr rfl) with h | h <;> simp [K, h]
  · rcases mem_pair_min_max (D := E) (min f' e') (.inl rfl) with h | h <;> simp [K, h]

private theorem canCut_sound_left {F : Family} {p q : Nat} {D E : List Vec}
    {mt : MoveTable} {Lold : QuadLayer}
    (hs : Shape F p q D E) (hp : p.Prime) (htp : table p D = true)
    (hmt : validMoveTable p q D E mt = true)
    (hsafe : SafeQuad F p q D E Lold)
    {ix t d c f e kind : Nat}
    (hix : ix < 12) (ht : t < 24) (hk23 : kind = 2 ∨ kind = 3)
    (hcut : canCut D.length E.length mt Lold ix t d c f e kind = true) :
    Banned F (repAt ix) (stateBundle p q D E t d c f e) := by
  have hbounds := canCut_bounds hcut
  unfold canCut at hcut
  rw [ite_eq_right (not_cut_bounds_failure hbounds)] at hcut
  obtain ⟨hdc, hc, hfe, he⟩ := hbounds
  have hd : d < D.length := Nat.lt_trans hdc hc
  have hf : f < E.length := Nat.lt_trans hfe he
  have ha : t % 4 < 4 := by omega
  have hb : t / 4 < 6 := by omega
  have hk0 : kind ≠ 0 := by omega
  have hk1 : kind ≠ 1 := by omega
  rw [ite_eq_right (by simp [hk0]), ite_eq_right (by simp [hk1])] at hcut
  have hcond : (kind == 2 || kind == 3) = true := by rcases hk23 with rfl | rfl <;> rfl
  rw [ite_eq_left hcond] at hcut
  set l := if kind == 2 then d else c
  have hl : l < D.length := by rcases hk23 with rfl | rfl <;> simp [l, hd, hc]
  have hlMem : ((p : Int), dirAt D l) ∈ stateBundle p q D E t d c f e := by
    rcases hk23 with rfl | rfl <;> simp [l, stateBundle]
  set m := mt.get 11 (ix * 128 + 64 + l)
  have hvm : validMove p q D E ix 2 l m = true :=
    validMove_of_table hmt hix 2 l (by decide) hl
  simp only [validMove, primeOf, dirsOf,
    beq_self_eq_true, Bool.true_or, Bool.false_or, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq,
    show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    show (2 == 3) = false from rfl] at hvm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, hbIdx⟩, horth⟩, hal1⟩, hal2⟩, hal3⟩, hx11⟩, h2⟩, hbc⟩, hi0⟩, hi1⟩,
    hi3, hinj3⟩ := hvm
  obtain ⟨ha'lt, hpush3⟩ := checkImg_spec hi0 ha
  obtain ⟨hb'lt, hpush5⟩ := checkImg_spec hi1 hb
  obtain ⟨hf'lt, hpushE1⟩ := checkImg_spec hi3 hf
  obtain ⟨he'lt, hpushE2⟩ := checkImg_spec hi3 he
  have hneFE : unpackImg 5 m.img3 f ≠ unpackImg 5 m.img3 e :=
    checkInjective_spec hinj3 hf he (Nat.ne_of_lt hfe)
  set a' := unpackImg 2 m.img0 (t % 4)
  set b' := unpackImg 3 m.img1 (t / 4)
  set f' := unpackImg 5 m.img3 f
  set e' := unpackImg 5 m.img3 e
  have ha'4 : a' < 4 := ha'lt
  have hb'6 : b' < 6 := hb'lt
  have ht' : b' * 4 + a' < 24 := by omega
  have ht'mod : (b' * 4 + a') % 4 = a' := by omega
  have ht'div : (b' * 4 + a') / 4 = b' := by omega
  let K : Bundle := [(3, dir3At a'), (5, dir5At b'), (q, dirAt E e'), (q, dirAt E f')]
  have hjump : jump (modulus F) p (repAt ix) (repAt m.yIdx) (stateBundle p q D E t d c f e) K
      (dirAt D l) (dirAt D m.bIdx) m.c m.mat = true := by
    unfold jump
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq,
      List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by exact_mod_cast hp.pos, dvd_mod_p hs⟩, horth⟩, hlMem⟩,
      hal1⟩, hal2⟩, hal3⟩, hx11⟩, h2⟩, hbc⟩, ?_⟩
    intro a ha'
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl
    · exact ⟨dvd_mod_3 hs, pushed_mono hpush3 (by simp [stateBundle, dir3At, dirAt])⟩
    · exact ⟨dvd_mod_5 hs, pushed_mono hpush5 (by simp [stateBundle, dir5At, dirAt])⟩
    · exact ⟨dvd_mod_q hs, pushed_mono hpushE2 (by simp [stateBundle])⟩
    · exact ⟨dvd_mod_q hs, pushed_mono hpushE1 (by simp [stateBundle])⟩
  apply propagate hjump
  apply Lines.complete (spec_p hs) hp htp
  intro g hg hne
  obtain ⟨gIdx, hgIdx, rfl⟩ := List.mem_iff_getElem.mp hg
  have hgEq : D[gIdx] = dirAt D gIdx := by
    rw [dirAt, List.getElem?_eq_getElem hgIdx, Option.getD_some]
  have hneIdx : gIdx ≠ m.bIdx := by
    intro heq; apply hne; rw [hgEq, heq]
  have hall := List.all_eq_true.mp hcut gIdx (List.mem_range.mpr hgIdx)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hall
  have hbit : (Lold.get 9 (m.yIdx * 24 + (b' * 4 + a'))).testBit
      (qPairs E.length * sortPair m.bIdx gIdx + sortPair f' e') = false :=
    hall.resolve_left hneIdx
  have hlive : LiveAt Lold m.yIdx (b' * 4 + a') E.length
      (min m.bIdx gIdx) (max m.bIdx gIdx) (min f' e') (max f' e') = false := by
    unfold LiveAt bitPos
    rw [← sortPair_min_max (Ne.symm hneIdx), ← sortPair_min_max hneFE]
    exact hbit
  have hdst := hsafe m.yIdx hy (b' * 4 + a') ht'
    (min m.bIdx gIdx) (max m.bIdx gIdx) (min_lt_max (Ne.symm hneIdx)) (max_lt hbIdx hgIdx)
    (min f' e') (max f' e') (min_lt_max hneFE) (max_lt hf'lt he'lt) hlive
  apply Lines.extend hdst
  intro a ha'
  simp only [stateBundle, ht'mod, ht'div, List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases mem_pair_min_max (D := D) (min m.bIdx gIdx) (.inl rfl) with h | h
    · simp [K, h]
    · simp [K, h, ← hgEq]
  · rcases mem_pair_min_max (D := D) (max m.bIdx gIdx) (.inr rfl) with h | h
    · simp [K, h]
    · simp [K, h, ← hgEq]
  · simp [K]
  · simp [K]
  · rcases mem_pair_min_max (D := E) (max f' e') (.inr rfl) with h | h <;> simp [K, h]
  · rcases mem_pair_min_max (D := E) (min f' e') (.inl rfl) with h | h <;> simp [K, h]

private theorem canCut_sound_right {F : Family} {p q : Nat} {D E : List Vec}
    {mt : MoveTable} {Lold : QuadLayer}
    (hs : Shape F p q D E) (hq : q.Prime) (htq : table q E = true)
    (hmt : validMoveTable p q D E mt = true)
    (hsafe : SafeQuad F p q D E Lold)
    {ix t d c f e kind : Nat}
    (hix : ix < 12) (ht : t < 24) (hk45 : kind = 4 ∨ kind = 5)
    (hcut : canCut D.length E.length mt Lold ix t d c f e kind = true) :
    Banned F (repAt ix) (stateBundle p q D E t d c f e) := by
  have hbounds := canCut_bounds hcut
  unfold canCut at hcut
  rw [ite_eq_right (not_cut_bounds_failure hbounds)] at hcut
  obtain ⟨hdc, hc, hfe, he⟩ := hbounds
  have hd : d < D.length := Nat.lt_trans hdc hc
  have hf : f < E.length := Nat.lt_trans hfe he
  have ha : t % 4 < 4 := by omega
  have hb : t / 4 < 6 := by omega
  have hk0 : kind ≠ 0 := by omega
  have hk1 : kind ≠ 1 := by omega
  have hnot23 : (kind == 2 || kind == 3) = false := by
    rcases hk45 with rfl | rfl <;> rfl
  rw [ite_eq_right (by simp [hk0]), ite_eq_right (by simp [hk1]),
    ite_eq_right (by simp [hnot23])] at hcut
  have hcond : (kind == 4 || kind == 5) = true := by rcases hk45 with rfl | rfl <;> rfl
  rw [ite_eq_left hcond] at hcut
  set l := if kind == 4 then f else e
  have hl : l < E.length := by rcases hk45 with rfl | rfl <;> simp [l, hf, he]
  have hlMem : ((q : Int), dirAt E l) ∈ stateBundle p q D E t d c f e := by
    rcases hk45 with rfl | rfl <;> simp [l, stateBundle]
  set m := mt.get 11 (ix * 128 + 96 + l)
  have hvm : validMove p q D E ix 3 l m = true :=
    validMove_of_table hmt hix 3 l (by decide) hl
  simp only [validMove, primeOf, dirsOf,
    beq_self_eq_true, Bool.true_or, Bool.false_or, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq,
    show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
    show (3 == 2) = false from rfl] at hvm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hy, hbIdx⟩, horth⟩, hal1⟩, hal2⟩, hal3⟩, hx11⟩, h2⟩, hbc⟩, hi0⟩, hi1⟩,
    hi2, hinj2⟩ := hvm
  obtain ⟨ha'lt, hpush3⟩ := checkImg_spec hi0 ha
  obtain ⟨hb'lt, hpush5⟩ := checkImg_spec hi1 hb
  obtain ⟨hd'lt, hpushD1⟩ := checkImg_spec hi2 hd
  obtain ⟨hc'lt, hpushD2⟩ := checkImg_spec hi2 hc
  have hneDC : unpackImg 5 m.img2 d ≠ unpackImg 5 m.img2 c :=
    checkInjective_spec hinj2 hd hc (Nat.ne_of_lt hdc)
  set a' := unpackImg 2 m.img0 (t % 4)
  set b' := unpackImg 3 m.img1 (t / 4)
  set d' := unpackImg 5 m.img2 d
  set c' := unpackImg 5 m.img2 c
  have ha'4 : a' < 4 := ha'lt
  have hb'6 : b' < 6 := hb'lt
  have ht' : b' * 4 + a' < 24 := by omega
  have ht'mod : (b' * 4 + a') % 4 = a' := by omega
  have ht'div : (b' * 4 + a') / 4 = b' := by omega
  let K : Bundle := [(3, dir3At a'), (5, dir5At b'), (p, dirAt D d'), (p, dirAt D c')]
  have hjump : jump (modulus F) q (repAt ix) (repAt m.yIdx) (stateBundle p q D E t d c f
    e) K
      (dirAt E l) (dirAt E m.bIdx) m.c m.mat = true := by
    unfold jump
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq,
      List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by exact_mod_cast hq.pos, dvd_mod_q hs⟩, horth⟩, hlMem⟩,
      hal1⟩, hal2⟩, hal3⟩, hx11⟩, h2⟩, hbc⟩, ?_⟩
    intro a ha'
    simp only [K, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl
    · exact ⟨dvd_mod_3 hs, pushed_mono hpush3 (by simp [stateBundle, dir3At, dirAt])⟩
    · exact ⟨dvd_mod_5 hs, pushed_mono hpush5 (by simp [stateBundle, dir5At, dirAt])⟩
    · exact ⟨dvd_mod_p hs, pushed_mono hpushD1 (by simp [stateBundle])⟩
    · exact ⟨dvd_mod_p hs, pushed_mono hpushD2 (by simp [stateBundle])⟩
  apply propagate hjump
  apply Lines.complete (spec_q hs) hq htq
  intro g hg hne
  obtain ⟨gIdx, hgIdx, rfl⟩ := List.mem_iff_getElem.mp hg
  have hgEq : E[gIdx] = dirAt E gIdx := by
    rw [dirAt, List.getElem?_eq_getElem hgIdx, Option.getD_some]
  have hneIdx : gIdx ≠ m.bIdx := by
    intro heq; apply hne; rw [hgEq, heq]
  have hall := List.all_eq_true.mp hcut gIdx (List.mem_range.mpr hgIdx)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hall
  have hbit : (Lold.get 9 (m.yIdx * 24 + (b' * 4 + a'))).testBit
      (qPairs E.length * sortPair d' c' + sortPair m.bIdx gIdx) = false :=
    hall.resolve_left hneIdx
  have hlive : LiveAt Lold m.yIdx (b' * 4 + a') E.length
      (min d' c') (max d' c') (min m.bIdx gIdx) (max m.bIdx gIdx) = false := by
    unfold LiveAt bitPos
    rw [← sortPair_min_max hneDC, ← sortPair_min_max (Ne.symm hneIdx)]
    exact hbit
  have hdst := hsafe m.yIdx hy (b' * 4 + a') ht'
    (min d' c') (max d' c') (min_lt_max hneDC) (max_lt hd'lt hc'lt)
    (min m.bIdx gIdx) (max m.bIdx gIdx) (min_lt_max (Ne.symm hneIdx)) (max_lt hbIdx hgIdx)
      hlive
  apply Lines.extend hdst
  intro a ha'
  simp only [stateBundle, ht'mod, ht'div, List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases mem_pair_min_max (D := D) (min d' c') (.inl rfl) with h | h <;> simp [K, h]
  · rcases mem_pair_min_max (D := D) (max d' c') (.inr rfl) with h | h <;> simp [K, h]
  · simp [K]
  · simp [K]
  · rcases mem_pair_min_max (D := E) (max m.bIdx gIdx) (.inr rfl) with h | h
    · simp [K, h]
    · simp [K, h, ← hgEq]
  · rcases mem_pair_min_max (D := E) (min m.bIdx gIdx) (.inl rfl) with h | h
    · simp [K, h]
    · simp [K, h, ← hgEq]

theorem canCut_sound {F : Family} {p q : Nat} {D E : List Vec}
    {mt : MoveTable} {Lold : QuadLayer}
    (hs : Shape F p q D E)
    (hp : p.Prime) (hq : q.Prime)
    (htp : table p D = true) (htq : table q E = true)
    (hmt : validMoveTable p q D E mt = true)
    (hsafe : SafeQuad F p q D E Lold)
    {ix t d c f e kind : Nat}
    (hix : ix < 12) (ht : t < 24)
    (hcut : canCut D.length E.length mt Lold ix t d c f e kind = true) :
    d < c ∧ c < D.length ∧ f < e ∧ e < E.length ∧
    Banned F (repAt ix) (stateBundle p q D E t d c f e) := by
  have hbounds := canCut_bounds hcut
  refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2, ?_⟩
  by_cases hk0 : kind = 0
  · subst kind
    exact canCut_sound_three hs hmt hsafe hix ht hcut
  by_cases hk1 : kind = 1
  · subst kind
    exact canCut_sound_five hs hmt hsafe hix ht hcut
  by_cases hk23 : kind = 2 ∨ kind = 3
  · exact canCut_sound_left hs hp htp hmt hsafe hix ht hk23 hcut
  by_cases hk45 : kind = 4 ∨ kind = 5
  · exact canCut_sound_right hs hq htq hmt hsafe hix ht hk45 hcut
  have hnot23 : (kind == 2 || kind == 3) = false := by simpa using hk23
  have hnot45 : (kind == 4 || kind == 5) = false := by simpa using hk45
  unfold canCut at hcut
  rw [ite_eq_right (not_cut_bounds_failure hbounds),
    ite_eq_right (by simp [hk0]), ite_eq_right (by simp [hk1]),
    ite_eq_right (by simp [hnot23]), ite_eq_right (by simp [hnot45])] at hcut
  contradiction

/-! ### Round Advancement via Packed Cut Lists -/
lemma removedCell_sound {F : Family} {p q : Nat} {D E : List Vec}
    {mt : MoveTable} {Lold : QuadLayer}
    (hs : Shape F p q D E) (hp : p.Prime) (hq : q.Prime)
    (htp : table p D = true) (htq : table q E = true)
    (hmt : validMoveTable p q D E mt = true)
    (hsafe : SafeQuad F p q D E Lold)
    {ix t d c f e : Nat} (hix : ix < 12) (ht : t < 24)
    (hdc : d < c) (hc : c < D.length) (hfe : f < e) (he : e < E.length)
    {cuts : List Nat}
    (hbit : (removedCell D.length E.length mt Lold ix t cuts).testBit (bitPos E.length d c f e) =
      true) :
    Banned F (repAt ix) (stateBundle p q D E t d c f e) := by
  induction cuts with
  | nil => simp [removedCell] at hbit
  | cons v vs ih =>
    rw [removedCell, Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h | h
    · split at h
      next hcut =>
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
        obtain ⟨hd', hc', hf', he', hban⟩ := canCut_sound hs hp hq htp htq hmt hsafe hix ht hcut
        obtain ⟨rfl, rfl, rfl, rfl⟩ := bitPos_inj hd' hf' he' hdc hfe he h
        exact hban
      · simp at h
    · exact ih h

theorem advanceQuad {F : Family} {p q : Nat} {D E : List Vec}
    {mt : MoveTable} {Lold Lnew : QuadLayer}
    (hs : Shape F p q D E) (hp : p.Prime) (hq : q.Prime)
    (htp : table p D = true) (htq : table q E = true)
    (hmt : validMoveTable p q D E mt = true)
    (hsafe : SafeQuad F p q D E Lold)
    (hround : RoundOk D.length E.length mt Lold Lnew) :
    SafeQuad F p q D E Lnew := by
  intro ix hix t ht d c hdc hc f e hfe he hnew
  by_cases hold : LiveAt Lold ix t E.length d c f e = false
  · exact hsafe ix hix t ht d c hdc hc f e hfe he hold
  obtain ⟨repCuts, hrep⟩ := hround ix hix
  have hcell := List.all_eq_true.mp hrep t (List.mem_range.mpr ht)
  rw [validCell, beq_iff_eq] at hcell
  have hbit := congrArg (fun m : Nat => m.testBit (bitPos E.length d c f e)) hcell
  have htold : (Lold.get 9 (ix * 24 + t)).testBit (bitPos E.length d c f e) = true := by
    simpa [LiveAt] using hold
  have hfnew : (Lnew.get 9 (ix * 24 + t)).testBit (bitPos E.length d c f e) = false := hnew
  simp only [Nat.testBit_and, Nat.testBit_or, htold, hfnew, Bool.true_and, Bool.false_or] at hbit
  exact removedCell_sound hs hp hq htp htq hmt hsafe hix ht hdc hc hfe he hbit

/-! ### Final Layer Retention: QuadLayer -> DataFor -/

/-- Check the label eq condition in the quad prune lite proof reduction. -/
def labelEq (a b : Label) : Bool :=
  a.x == b.x && a.lines == b.lines && a.back == b.back && a.go == b.go

lemma labelEq_eq {a b : Label} (h : labelEq a b = true) : a = b := by
  cases a; cases b
  simp only [labelEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

/-- Check the kept ok condition in the quad prune lite proof reduction. -/
def keptOk (F : Family) (q : Nat) (D E : List Vec) (ix t d c f e key : Nat) : Bool :=
  decide (d < c) && decide (c < D.length) && decide (f < e) && decide (e < E.length) &&
  (Twins.keys F.states).contains key &&
  let lbl := Mark.decode F.b key
  let target := stateLabel q D E ix t d c f e
  (labelEq lbl target || labelEq lbl (Twins.flip target))

/-- The kept mask data for the quad prune lite proof construction. -/
def keptMask (F : Family) (q : Nat) (D E : List Vec) (ix t : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (v, key) :: rest =>
    let d := v &&& 31
    let c := (v >>> 5) &&& 31
    let f := (v >>> 10) &&& 31
    let e := (v >>> 15) &&& 31
    (if keptOk F q D E ix t d c f e key then 1 <<< bitPos E.length d c f e else 0) |||
      keptMask F q D E ix t rest

lemma keptMask_sound {F : Family} {q : Nat} {D E : List Vec} {ix t d c f e : Nat}
    (hdc : d < c) (hc : c < D.length) (hfe : f < e) (he : e < E.length)
    {entries : List (Nat × Nat)}
    (hbit : (keptMask F q D E ix t entries).testBit (bitPos E.length d c f e) = true) :
    Twins.Retained F (stateLabel q D E ix t d c f e) := by
  induction entries with
  | nil => simp [keptMask] at hbit
  | cons p rest ih =>
    rcases p with ⟨v, key⟩
    rw [keptMask, Nat.testBit_or, Bool.or_eq_true] at hbit
    rcases hbit with h | h
    · split at h
      next hok =>
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
        simp only [keptOk, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
          Bool.or_eq_true] at hok
        obtain ⟨⟨⟨⟨⟨hd', hc'⟩, hf'⟩, he'⟩, hkey⟩, heq⟩ := hok
        obtain ⟨rfl, rfl, rfl, rfl⟩ := bitPos_inj hd' hf' he' hdc hfe he h
        refine ⟨key, Twins.listed.mpr hkey, ?_⟩
        rcases heq with h1 | h2
        · exact .inl (labelEq_eq h1)
        · exact .inr (labelEq_eq h2)
      · simp at h
    · exact ih h

/-- The check final data for the quad prune lite proof construction. -/
def checkFinal (F : Family) (q : Nat) (D E : List Vec) (Lfin : QuadLayer)
    (keptAll : List (List (List (Nat × Nat)))) : Bool :=
  (List.range 12).all fun ix =>
    let row := keptAll[ix]?.getD []
    (List.range 24).all fun t =>
      let m := Lfin.get 9 (ix * 24 + t)
      (m &&& keptMask F q D E ix t (row[t]?.getD [])) == m

theorem dataForOfFinal {F : Family} {p q : Nat} {D E : List Vec}
    {B : Vec → Exceptions} {Lfin : QuadLayer}
    {keptAll : List (List (List (Nat × Nat)))}
    (hs : Shape F p q D E)
    (faces : ∀ x ∈ book0.reps, Six p q D E x (B x))
    (hsafe : SafeQuad F p q D E Lfin)
    (hfin : checkFinal F q D E Lfin keptAll = true) :
    DataFor F p q D E := by
  intro x hx
  refine ⟨B x, faces x hx, ?_⟩
  obtain ⟨ix, hix, rfl⟩ := List.mem_iff_getElem.mp hx
  have hrepEq : book0.reps[ix] = repAt ix := by
    rw [repAt, List.getElem?_eq_getElem hix, Option.getD_some]
  have hix12 : ix < 12 := hix
  intro u hu v hv d f hdf e g heg _
  obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu
  obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨md, mf, od⟩ := ordered_pair hs.ordD hdf
  obtain ⟨me, mg, oe⟩ := ordered_pair hs.ordE heg
  have hiu4 : iu < 4 := hiu
  have hiv6 : iv < 6 := hiv
  let t := 4 * iv + iu
  have ht : t < 24 := by omega
  have htmod : t % 4 = iu := by omega
  have htdiv : t / 4 = iv := by omega
  let dIdx := D.idxOf d
  let cIdx := D.idxOf f
  let fIdx := E.idxOf e
  let eIdx := E.idxOf g
  have hcLt : cIdx < D.length := List.idxOf_lt_length_of_mem mf
  have heLt : eIdx < E.length := List.idxOf_lt_length_of_mem mg
  have hdEq : dirAt D dIdx = d := by
    have hlt := List.idxOf_lt_length_of_mem md
    rw [dirAt, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf]
  have hcEq : dirAt D cIdx = f := by
    rw [dirAt, List.getElem?_eq_getElem hcLt, Option.getD_some, List.getElem_idxOf]
  have hfEq : dirAt E fIdx = e := by
    have hlt := List.idxOf_lt_length_of_mem me
    rw [dirAt, List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_idxOf]
  have heEq : dirAt E eIdx = g := by
    rw [dirAt, List.getElem?_eq_getElem heLt, Option.getD_some, List.getElem_idxOf]
  have huEq : dir3At (t % 4) = dirs3[iu] := by
    rw [htmod, dir3At, List.getElem?_eq_getElem hiu, Option.getD_some]; rfl
  have hvEq : dir5At (t / 4) = dirs5[iv] := by
    rw [htdiv, dir5At, List.getElem?_eq_getElem hiv, Option.getD_some]; rfl
  have hlbl : stateLabel q D E ix t dIdx cIdx fIdx eIdx =
      ⟨book0.reps[ix], auxLines q dirs3[iu] dirs5[iv] e g, d, f⟩ := by
    unfold stateLabel
    rw [← hrepEq, huEq, hvEq, hdEq, hcEq, hfEq, heEq]; rfl
  by_cases hlive : LiveAt Lfin ix t E.length dIdx cIdx fIdx eIdx = false
  · right
    have hban := hsafe ix hix12 t ht dIdx cIdx od hcLt fIdx eIdx oe heLt hlive
    apply bans.mp
    rw [hrepEq]
    change Banned F (repAt ix) ((F.b.p, d) :: (F.b.p, f) :: auxLines q dirs3[iu] dirs5[iv] e g)
    rw [hs.primary, ← huEq, ← hvEq, ← hdEq, ← hcEq, ← hfEq, ← heEq]
    exact hban
  · left
    have h1 := List.all_eq_true.mp hfin ix (List.mem_range.mpr hix12)
    have h2 := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
    rw [beq_iff_eq] at h2
    have hbit := congrArg (fun m : Nat => m.testBit (bitPos E.length dIdx cIdx fIdx eIdx)) h2
    have htrue : (Lfin.get 9 (ix * 24 + t)).testBit (bitPos E.length dIdx cIdx fIdx eIdx) = true
      := by
      simpa [LiveAt] using hlive
    simp only [Nat.testBit_and, htrue, Bool.true_and] at hbit
    have hret := keptMask_sound od hcLt oe heLt hbit
    rwa [hlbl] at hret

end Sun273568.Quad.Lite
