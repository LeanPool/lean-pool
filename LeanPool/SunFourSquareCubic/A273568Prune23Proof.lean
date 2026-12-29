/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Prune23Defs
public import LeanPool.SunFourSquareCubic.A273568TripleFaces

/-! # Prune23Proof -/

@[expose] public section

namespace Sun273568.Prune23
open Lines Mark Triples Sun273568.Field OddGrid


/-- Labels excluded from the live mask have a rejection proof. -/
def Safe (M : Layer) : Prop :=
  ∀ x ∈ book0.reps, ∀ n < 24840, (live M x).testBit n = false → Banned set7 x (state n)

/-- The face data condition used in the prune23proof argument. -/
def FaceData (M : Layer) : Prop :=
  ∀ x ∈ book0.reps, Six 23 dirs23 x (live M x)

lemma norm {i j k : ℕ} (hj : j < 15) (hk : k < 276) :
    let n := idx dirs23 i j k
    n / 4140 = i ∧ n / 276 % 15 = j ∧ n % 276 = k := by
  change (4140 * i + (276 * j + k)) / 4140 = i ∧ (4140 * i + (276 * j + k)) / 276 % 15 = j ∧
    (4140 * i + (276 * j + k)) % 276 = k
  omega

lemma state_eq {i j k : ℕ} {L : Bundle} {b g : Vec}
    (hj : j < 15) (hk : k < width dirs23) (ha : AtPair 23 dirs23 L b g i j k) :
    state (idx dirs23 i j k) = (3, g)::(3, b)::L := by
  obtain ⟨a, c, d⟩ := norm (i:=i) hj (show k < 276 from hk)
  obtain ⟨u, t, v, ht, hv, rfl⟩ := ha
  rw [state, a, c, d, choosePair, choosePair, choosePair, u, ht, hv]
  rfl

lemma pair_hit {q : ℤ} {D : List Vec} {z : Vec} {i : ℕ}
    (hi : i < width D) (h : Perp (choosePair q D i) z) : Hit q D z i := by
  have hl : i < (List.sublistsLen 2 D).length := by rw [List.length_sublistsLen];exact hi
  have he := List.getElem?_eq_getElem hl
  refine ⟨_, he, ?_⟩
  intro d hd
  apply h (q, d)
  rw [choosePair, he, Option.getD_some]
  exact List.mem_reverse.mpr (List.mem_map.mpr ⟨_, hd, rfl⟩)

theorem initial {M : Layer} (h : FaceData M) : Safe M := by
  intro x hx n hn hb z _ hz
  let i := n / 4140
  let j := n / 276 % 15
  let k := n % 276
  have hi : i < 6 := by unfold i;omega
  have hj : j < 15 := by unfold j;omega
  have hk : k < 276 := by unfold k;omega
  have e : idx dirs23 i j k = n := by
    change 4140 * (n / 4140) + (276 * (n / 276 % 15) + n % 276) = n
    omega
  rw [← e] at hb
  apply Rejected.direct
  change Faces 8 (15 * (23 : ℤ)) x z
  have cop : IsCoprime 15 (23 : ℤ) := ⟨20, -13, by decide⟩
  apply Triples.certified (p:=23) (D:=dirs23) (i:=i) (j:=j) (k:=k) cop hi hj hk _ _ _ (h x hx) hb
  · apply pair_hit (D:=dirs3) (i:=i) hi
    exact fun t ht => hz _ (List.mem_append_left _ (List.mem_append_left _ ht))
  · apply pair_hit (D:=dirs5) (i:=j) hj
    exact fun t ht => hz _ (List.mem_append_left _ (List.mem_append_right _ ht))
  · apply pair_hit (D:=dirs23) (i:=k) hk
    exact fun t ht => hz _ (List.mem_append_right _ ht)

lemma allowed {p : ℕ} (h : (p == 3 || p == 5 || p == 23) = true) :
    (p, true) ∈ Projective.spec set7 ∧ p.Prime ∧ table p (branch p) = true := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl|rfl)|rfl
  · exact ⟨by decide, by decide, Field.ok3⟩
  · exact ⟨by decide, by decide, Field.ok5⟩
  · exact ⟨by decide, by decide, Field.ok23⟩

lemma destination {M : Layer} {y : Vec} {L : Bundle} {n : ℕ} (hm : Safe M)
    (hy : y ∈ book0.reps) (h : dest (live M y) L n = true) : Banned set7 y L := by
  simp only [dest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true,
    List.contains_iff_mem] at h
  exact Lines.extend (hm y hy n h.1.1 h.1.2) (fun _ ha => h.2 _ ha)

lemma successors {M : Layer} {q : ℕ} {y b : Vec} {K : Bundle} {D : List Vec} {ns : List ℕ}
    (hm : Safe M) (hy : y ∈ book0.reps) (h : reaches (live M y) q K b D ns = true) :
    ∀ d ∈ D, d ≠ b → Banned set7 y ((q, d)::(q, b)::K) := by
  induction D generalizing ns with
  | nil => simp
  | cons a D ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      rw [reaches, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      intro d hd hne
      rcases List.mem_cons.mp hd with rfl|hd
      · exact destination hm hy (h.1.resolve_left hne)
      · exact ih h.2 d hd hne

theorem pass_sound {M : Layer} {x : Vec} {r : Cut}
    (hm : Safe M) (h : passes M x r = true) : Banned set7 x (state r.src) := by
  simp only [passes, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨hp, hy⟩, he⟩, hn⟩ := h
  obtain ⟨hs, hp, ht⟩ := allowed hp
  have step : jump (modulus set7) r.q x r.y (state r.src) r.rest r.d r.b r.c r.mat = true := he
  exact propagate step (Lines.complete hs hp ht (successors hm hy hn))

lemma killed {M : Layer} {x : Vec} {n : ℕ} {l : List Cut}
    (hm : Safe M) (h : (removed M x l).testBit n = true) : Banned set7 x (state n) := by
  induction l with
  | nil => simp [removed] at h
  | cons a l ih =>
    rw [removed, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next ha =>
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst n
        exact pass_sound hm ha
      · simp at h
    · exact ih h

/-- Certificate data for every representative in one pruning round. -/
def Round (M N : Layer) : Prop := ∀ x ∈ book0.reps, ∃ l, validRow M N x l = true

theorem advance {M N : Layer} (hm : Safe M) (h : Round M N) : Safe N := by
  intro x hx n hn hb
  by_cases e : (live M x).testBit n = false
  · exact hm x hx n hn e
  obtain ⟨l, hh⟩ := h x hx
  rw [validRow, beq_iff_eq] at hh
  have he := congrArg (fun v : ℕ => v.testBit n) hh
  have ht : (live M x).testBit n = true := by simpa using e
  simp only [Nat.testBit_and, Nat.testBit_or, ht, hb, Bool.true_and, Bool.false_or] at he
  exact killed hm he

/-- Witnesses for every live position in the terminal layer. -/
def Final (M : Layer) := ∀ x ∈ book0.reps, ∃ l, retainedMask x l = live M x

lemma listed_bit {x : Vec} {n : ℕ} {l : List (ℕ × ℕ)}
    (h : (retainedMask x l).testBit n = true) : ∃ i, kept x n i = true := by
  induction l with
  | nil => simp [retainedMask] at h
  | cons a l ih =>
    rcases a with ⟨m, i⟩
    rw [retainedMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      next ha =>
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst n
        exact ⟨i, ha⟩
      · simp at h
    · exact ih h

/-- The solved data for the prune23proof construction. -/
def Solved (F : Family) := ∀ x ∈ book0.reps, ∀ L ∈ bundles F.b.other,
    ∀ b g : Vec, [b, g] ∈ List.sublistsLen 2 F.b.dirs →
      let a : Label := ⟨x, L, b, g⟩
      Twins.Retained F a ∨ AllReject F a

theorem finish {M : Layer} (hm : Safe M) (hf : Final M) : Solved set7 := by
  intro x hx L hl b g hg
  have hs : Shape set7 23 dirs23 := ⟨rfl, rfl, rfl, 16, 576, rfl⟩
  obtain ⟨i, hi, j, hj, k, hk, ha⟩ := locate hs hl hg
  have he := state_eq hj hk ha
  let n := idx dirs23 i j k
  have hn : n < 24840 := by
    change k < 276 at hk
    change 4140 * i + (276 * j + k) < 24840
    omega
  by_cases h : (live M x).testBit n = false
  · have ban := hm x hx n hn h
    rw [show state n = _ from he] at ban
    right
    intro z hz hz'
    apply ban z hz
    intro a ha'
    rcases List.mem_cons.mp ha' with rfl|ha'
    · exact hz'.2.2
    rcases List.mem_cons.mp ha' with rfl|ha'
    · exact hz'.2.1
    exact hz'.1 a ha'
  · obtain ⟨l, e⟩ := hf x hx
    obtain ⟨u, hu⟩ := listed_bit (l:=l) (x:=x) (n:=n) (by rw [e];simpa using h)
    simp only [kept, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hu
    obtain ⟨⟨hi, hx'⟩, eq⟩ := hu
    rw [show state n = _ from he] at eq
    simp only [List.cons.injEq, Prod.mk.injEq] at eq
    left
    refine ⟨u, Twins.listed.mpr hi, .inl ?_⟩
    change Mark.decode book7 u = _
    rw [eq.1.2, eq.2.1.2, eq.2.2, ← hx']

end Sun273568.Prune23
