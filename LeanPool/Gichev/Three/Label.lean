/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Fan

/-!
# Alternating labels and the dimension bound
-/

@[expose] public section

noncomputable section
namespace OddZero
variable {X : Type} [InvolutiveNeg X]

/-- A labeling of vertices by a natural rank and a sign. -/
structure Paint (X : Type) where
  /-- The unsigned rank used to order vertex labels. -/
  rank : X → ℕ
  /-- Whether the vertex carries the positive sign. -/
  plus : X → Bool

namespace Paint
variable (p : Paint X)
/-- The first vertex of maximal rank among the initial candidate followed by the list. -/
def pick : List X → X → X
  | [], a => a
  | x::l, a => pick l (if p.rank a < p.rank x then x else a)

omit [InvolutiveNeg X] in
lemma pick_spec (l : List X) (a : X) :
    p.pick l a ∈ a::l ∧ ∀ x ∈ a::l, p.rank x ≤ p.rank (p.pick l a) := by
  induction l generalizing a with
  | nil => simp [pick]
  | cons x l ih =>
    rw [pick]
    split
    next h =>
      have t := ih x
      exact ⟨List.mem_cons_of_mem _ t.1, by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hs
        · exact h.le.trans (t.2 _ (by simp))
        exact t.2 _ hs⟩
    next h =>
      have t := ih a
      exact ⟨by simp only [List.mem_cons] at *; tauto, by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hs
        · exact t.2 _ (by simp)
        rcases List.mem_cons.mp hs with rfl|ht
        · exact (le_of_not_gt h).trans (t.2 _ (by simp))
        exact t.2 _ (by simp [ht])⟩

/-- The sign of the first vertex of maximal rank, with `false` for the empty list. -/
def top : List X → Bool
  | [] => false
  | x::l => p.plus (p.pick l x)

omit [InvolutiveNeg X] in
lemma witness {l : List X} (h : l ≠ []) :
    ∃ x ∈ l, p.plus x = p.top l ∧ ∀ y ∈ l, p.rank y ≤ p.rank x := by
  cases l with
  | nil => contradiction
  | cons a l => exact ⟨_, (p.pick_spec l a).1, rfl, (p.pick_spec l a).2⟩

/-- Antipodes of vertices in `S` have equal ranks and opposite signs. -/
structure OddOn (S : X → Prop) : Prop where
  rank : ∀ x, S x → p.rank (-x) = p.rank x
  sign : ∀ x, S x → p.plus (-x) = !(p.plus x)

variable {S : X → Prop}

lemma pick_flip (hp : p.OddOn S) (l : List X) (a : X)
    (hl : ∀ x ∈ a::l, S x) :
    p.pick (flipL l) (-a) = -p.pick l a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    rw [flip_cons, pick, pick, hp.rank _ (hl _ (by simp)), hp.rank _ (hl _ (by simp))]
    split
    · exact ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    exact ih _ (by intro y hy;apply hl;simp only [List.mem_cons] at *;tauto)

lemma top_flip (hp : p.OddOn S) (l : List X)
    (hl : ∀ x ∈ l, S x) (hne : l ≠ []) :
    p.top (flipL l) = !(p.top l) := by
  cases l with
  | nil => contradiction
  | cons a l =>
    rw [flip_cons, top, top, p.pick_flip hp l a hl, hp.sign _ (hl _ (p.pick_spec l a).1)]

/-- The alternating sign for each stage of the cochain construction, starting positive. -/
def want : ℕ → Bool
  | 0 => true
  | n + 1 => !(want n)

/-- The selected sign alternates with the dimension. -/
def flag : ℕ → Co X
  | 0 => fun _ => 1
  | n + 1 => fun l => if p.top l = want n then δ (flag n) l else 0

lemma descent (hp : p.OddOn S) (n) (l : List X)
    (len : l.length = n + 1) (hl : ∀ x ∈ l, S x) :
    p.flag (n + 1) l + p.flag (n + 1) (flipL l) = δ (p.flag n) l := by
  induction n generalizing l with
  | zero =>
    simp only [flag, p.top_flip hp l hl (by rintro rfl;simp at len)]
    unfold flipL
    rw [δmap]
    cases p.top l <;> simp [want]
  | succ n ih =>
    have hh : δ (p.flag (n + 1)) (flipL l) = δ (p.flag (n + 1)) l := by
      unfold flipL
      rw [δmap]
      have key := δlocal (g := δ (p.flag n)) (l:=l)
        (f:=fun s => p.flag (n + 1) s + p.flag (n + 1) (flipL s))
        (fun s hs he => ih s (by omega) (fun x hx => hl _ (hs hx)))
      rw [δsum, δδ] at key
      have hh := congrArg (fun z => δ (p.flag (n + 1)) l + z) key
      rw [←add_assoc, twice, zero_add, add_zero] at hh
      exact hh
    rw [show p.flag (n + 1 + 1) = fun t =>
      if p.top t = want (n + 1) then δ (p.flag (n + 1)) t else 0 by rw [flag]]
    simp only [p.top_flip hp l hl (by rintro rfl;simp at len), hh]
    cases p.top l <;> cases want (n + 1) <;> simp

omit [InvolutiveNeg X] in
lemma lower {n : ℕ} {l : List X} (len : l.length = n + 1)
    (h : p.flag (n + 1) l ≠ 0)
    (hcol : ∀ x ∈ l, ∀ y ∈ l, p.rank x = p.rank y → p.plus x = p.plus y) :
    ∃ x ∈ l, p.plus x = want n ∧ n < p.rank x + 1 := by
  induction n generalizing l
  all_goals
    rw [flag] at h
    dsimp only at h
    split at h
    case isFalse => contradiction
    rename_i ht
    obtain ⟨x, hx, hp, hm⟩ := p.witness (l:=l) (by rintro rfl;simp at len)
    refine ⟨x, hx, hp.trans ht, ?_⟩
  · omega
  · obtain ⟨s, hs, hle, he⟩ := face h
    rename_i n ih
    obtain ⟨y, hy, hyw, hyb⟩ := ih (l:=s) (by omega) he
      (fun a ha b hb => hcol _ (hs ha) _ (hs hb))
    have hle' := hm y (hs hy)
    have hne : p.rank y ≠ p.rank x := by
      intro eq
      have hh := hyw.symm.trans ((hcol y (hs hy) x hx eq).trans (hp.trans ht))
      change want n = !(want n) at hh
      exact (by decide : ∀ b : Bool, b ≠ !b) _ hh
    omega

end Paint
end OddZero
