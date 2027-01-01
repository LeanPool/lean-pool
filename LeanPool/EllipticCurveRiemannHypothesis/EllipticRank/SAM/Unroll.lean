/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.LawShortcuts
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Join

/-! # Paths, rules and games -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
variable {n : ℕˢ} {I J : NSA.Obj.{0}}
namespace Tree

open scoped Classical in
/-- The internal type of paths: lists of pairs in `J × Bool` of length at most `n`. -/
@[internal] def Path (n : ℕˢ) (J : NSA.Obj.{0}) : NSA.Obj.{0} :=
  ★({l : List (J × Bool) // l.length ≤ n})

open scoped Classical in
theorem small {n} {J : NSA.Obj.{0}} [HFinite J]
    (m : G.Mod (((hcard J * 2 + 1) ^ n : ℕˢ) : ℝˢ)) : G.Small (Path n J) := by
  have f : IsHFinite J := Fact.out
  obtain ⟨fi,h⟩ : IsHFinite (Path n J) ∧ hcard (Path n J) ≤ (hcard J * 2 + 1)^n := by
    standardize with f
    let E (l : {l : List (J × Bool) // l.length ≤ n}) (i : Fin n) := l.val[i.val]?
    have inj : Function.Injective E := by
      intro x y h; apply Subtype.ext; apply List.ext_getElem?; intro i
      by_cases a : i < n
      · exact congrFun h ⟨i,a⟩
      · have : n ≤ i := by omega
        rw [List.getElem?_eq_none (x.property.trans this),
            List.getElem?_eq_none (y.property.trans this)]
    refine ⟨Finite.of_injective E inj, (Nat.card_le_card_of_injective E inj).trans ?_⟩
    simp [Nat.card_fun, Nat.card_prod]
  exact .of_mod (fin := ⟨fi⟩) (by trop [(hnatCast_le (α:=ℝ)).mpr h])

open scoped Classical in
/-- The empty path. -/
@[internal] def nil : Path n J := ★(⟨[],by simp⟩)
open scoped Classical in
/-- The length of the path `p`, as a hypernatural number. -/
@[internal] def len (p : Path n J) : ℕˢ := ★(p.val.length)
open scoped Classical in
/-- The path `p` with the step `(j, b)` prepended, or `p` itself if it already has length `n`. -/
@[internal] def cons (j : J) (b : fixed Bool) (p : Path n J) : Path n J :=
  ★(if h : p.val.length < n then ⟨(j,b) :: p.val, by simpa⟩ else p)
open scoped Classical in
/-- The path `p` with the step `(j, b)` appended, or `p` itself if it already has length `n`. -/
@[internal] def snoc (p : Path n J) (j : J) (b : fixed Bool) : Path n J :=
  ★(if h : p.val.length < n then ⟨p.val ++ [(j,b)], by simpa⟩ else p)
open scoped Classical in
/-- The internal Boolean `false`, the left direction. -/
@[internal] def lft : fixed Bool := ★(false)
open scoped Classical in
/-- The internal Boolean `true`, the right direction. -/
@[internal] def rgt : fixed Bool := ★(true)

open scoped Classical in
/-- The path `p` with its first step removed. -/
@[internal] def tail (p : Path n J) : Path n J :=
    ★(⟨p.val.tail, by simp; have := p.property; omega⟩)
open scoped Classical in
/-- The letter of the first step of `p`, or `j` if `p` is empty. -/
@[internal] def head (p : Path n J) (j : J) : J := ★((p.val.headD (j,false)).1)
open scoped Classical in
/-- The Boolean of the first step of `p`, or `false` if `p` is empty. -/
@[internal] def bit (p : Path n J) : fixed Bool := ★((p.val.map Prod.snd).headD false)

open scoped Classical in
@[simp] theorem len_nil : len (nil : Path n J) = 0 := by standardize; rfl

open scoped Classical in
@[simp] theorem zero_iff {p : Path n J} : len p = 0 ↔ p = nil := by
    standardize; simp [Subtype.ext_iff]

open scoped Classical in
theorem cons_props {p : Path n J} (h : len p < n) (j k : J) (b : fixed Bool) :
    len (cons j b p) = len p+1 ∧ tail (cons j b p) = p ∧
    head (cons j b p) k = j ∧ bit (cons j b p) = b := by
  standardize with h; simp [h,List.headD]

open scoped Classical in
theorem cases_path (p : Path n J) :
    p = nil ∨ ∃ (q : Path n J) (j : J) (b : fixed Bool), len q < n ∧ p = cons j b q := by
  revert p; standardize
  rintro ⟨_|⟨⟨j,b⟩,t⟩,h⟩
  · exact Or.inl rfl
  simp only [List.length_cons] at h
  exact Or.inr ⟨⟨t,by omega⟩,j,b,h,(dite_eq_left h).symm⟩

open scoped Classical in
theorem len_cons {p : Path n J} (h : len p < n) (j : J) (b : fixed Bool) :
    len (cons j b p) = len p+1 := (cons_props h j j b).1

open scoped Classical in
theorem len_snoc {p : Path n J} (h : len p < n) (j : J) (b : fixed Bool) :
    len (snoc p j b) = len p+1 := by standardize with h; simp [h]

open scoped Classical in
@[simp] theorem snoc_nil (j : J) (b : fixed Bool) : snoc (nil : Path n J) j b = cons j b nil :=
  by standardize; rfl

open scoped Classical in
theorem snoc_cons {p : Path n J} (h : len p + 1 < n) (j : J) (b : fixed Bool)
    (k : J) (c : fixed Bool) :
    snoc (cons j b p) k c = cons j b (snoc p k c) := by
  standardize with h
  have : p.val.length < n := by omega
  simp [this,h]

open scoped Classical in
/-- The type `fixed ℕ ⟶ᵢ I ⟶ᵢ J ⟶ᵢ fixed Bool ⟶ᵢ I` of rules updating a state from a time, a letter
and a bit. -/
abbrev Rule (I J : NSA.Obj.{0}) := fixed ℕ ⟶ᵢ I ⟶ᵢ J ⟶ᵢ fixed Bool ⟶ᵢ I

open scoped Classical in
/-- The state obtained by folding a list of steps through the rule `r`, applying `r (remaining
length)` at each step. -/
def target' {α β : Type} (r : ℕ → α → β → Bool → α) : List (β × Bool) → α → α
  | [], i => i
  | (j,b)::q, i => target' r q (r q.length i j b)

open scoped Classical in
/-- The internal state reached from `i` by following the rule `r` along the path `p`. -/
@[internal] def target (r : Rule I J) (p : Path n J) (i : I) : I := ★(target' r p.val i)

open scoped Classical in
theorem target_cons (r : Rule I J) {p : Path n J} (h : len p < n) (j b i) :
    target r (cons j b p) i = target r p (r (len p) i j b) := by
  standardize with h; simp [h,target']

variable (n) [G.Small (Path n J)] [G.Small J] (r : Rule I J) (X : I → V.Sub)

open scoped Classical in
/-- lattice-tree witness relation -/
def rel (t : ℕˢ) (i : I) : (Πₕ _ : Path n J, V).Sub :=
  let e := Hom.eval (fun _ : Path n J => V)
  (⋀ₕ p, (if len p = t then (e p).preimage (X (target r p i)) else ⊤)) ⊓
    (⋀ₕ p, if len p < t then
      ((∑ₕ j, e (snoc p j lft)) - e p).ker ⊓
        (⋀ₕ j, (e (snoc p j lft) - e (snoc p j rgt)).ker)
      else ⊤)

open scoped Classical in
/-- The subobject of `V` obtained as the image under evaluation at the empty path of the relation
`rel n r X t i`. -/
def game (t : ℕˢ) (i : I) : V.Sub :=
  (Hom.eval (fun _ : Path n J => V) nil).image (rel n r X t i)

open scoped Classical in
@[legal] theorem legal_rel : Legal (@rel G kx C) := by unfold rel; legal
open scoped Classical in
@[legal] theorem legal_game : Legal (@game G kx C) := by unfold game; legal

open scoped Classical in
/-- The conditions for a path-indexed family `y` to be a winning strategy from `x`: legal, root
value `x`, leaves in `X (target r p i)`, sums over children equal the parent, and left and right
children agree. -/
structure Win (t : ℕˢ) (i : I) (x : V.El ⊤) (y : Path n J → V.El ⊤) : Prop where
  lic : Legal y
  nil : y nil = x
  leaf (p) : len p = t → y p ∈ₕ X (target r p i)
  sum (p) : len p < t → (∑ₑ j, y (snoc p j lft)) = y p
  fork (p) : len p < t → ∀ j, y (snoc p j lft) = y (snoc p j rgt)

open scoped Classical in
private theorem mem_if (p : Prop) [Decidable p] (x : V.El ⊤) (Y : V.Sub) :
    x ∈ₕ (if p then Y else ⊤) ↔ (p → x ∈ₕ Y) := by by_cases p <;> simp [*]

open scoped Classical in
theorem mem_game (lX : Legal X) {t i} {x : V.El ⊤} :
    x ∈ₕ game n r X t i ↔ ∃ y, Win n r X t i x y := by
  simp (disch := licit) only [game, rel, Hom.mem_image, Sub.mem_inf, Sub.mem_meet, mem_if,
      Hom.mem_preimage, Hom.eval_apply, Hom.mem_ker, Hom.sub_apply, Hom.sum_apply, sub_eq_zero]
  constructor
  · rintro ⟨y,⟨h,k⟩,e⟩
    exact ⟨y.eval,by legal,e,h,fun p l => (k p l).1,fun p l => (k p l).2⟩
  · rintro ⟨y,l,e,h,s,k⟩
    refine ⟨El.pi y, ?_⟩
    simp (disch := licit) only [El.eval_pi]
    exact ⟨⟨h,fun p l => ⟨s p l,k p l⟩⟩,e⟩

open scoped Classical in
@[simp] theorem target_nil (i : I) : target r (nil : Path n J) i = i := by
  standardize; rfl

open scoped Classical in
theorem game_zero (lX : Legal X) (i : I) : game n r X 0 i = X i := by
  ext x
  rw [mem_game n r X lX]
  constructor
  · rintro ⟨y,h⟩
    simpa [h.nil] using h.leaf nil len_nil
  · intro h
    refine ⟨fun _ => x,by legal,rfl,?_,?_,?_⟩
    · simpa
    all_goals intro p l; exact (not_lt_of_ge (by standardize; omega) l).elim

open scoped Classical in
theorem game_succ (lX : Legal X) (i : I) {t : ℕˢ} (tn : t < n) :
    game n r X (t+1) i = ⋁ₕ j,
      (game n r X t (r t i j lft) ⊓ game n r X t (r t i j rgt)) := by
  have m := @mem_game _ _ _ _ n I J _ _ r X lX
  have tn' : 0 < t+1 := by standardize; omega
  have nn : 0 < n := by standardize with tn; omega
  apply le_antisymm
  · rw [←leAt_top]
    intro x hx; obtain ⟨y,h⟩ := m.mp hx
    have ly := h.lic
    have k : len (nil : Path n J) < t+1 := len_nil ▸ tn'
    rw [←h.nil,←h.sum nil k]
    refine Sub.sum_mem_join ?_
    intro j
    suffices ∀ b, y (snoc nil j b) ∈ₕ game n r X t (r t i j b) from
      Sub.mem_inf.mpr ⟨this _, h.fork nil k j ▸ this _⟩
    intro b
    rw [snoc_nil,m]
    refine ⟨fun p => y (cons j b p),by legal,rfl,?_,?_,?_⟩
    · rintro p rfl
      rw [←target_cons r tn]
      exact h.leaf _ (len_cons tn _ _)
    all_goals
      intro p l
      have u : len p+1 < n := by
        revert tn l; standardize; omega
      have a : len (cons j b p) < t+1 := (len_cons (l.trans tn) _ _) ▸ by
        revert l; standardize; omega
    · simpa only [snoc_cons u] using h.sum _ a
    · simpa only [snoc_cons u] using h.fork _ a
  · refine Sub.join_le ?_
    intro j; rw [←leAt_top]; intro x hx
    rw [Sub.mem_inf,m,m] at hx
    obtain ⟨⟨y,hy⟩,z,hz⟩ := hx
    have ly := hy.lic; have lz := hz.lic
    let w (k : J) (b : fixed Bool) (p : Path n J) :=
      if k = j then (if b = lft then y p else z p) else 0
    have hw k b : Win n r X t (r t i k b) (if k = j then x else 0) (w k b) := by
      unfold w
      by_cases e : k = j
      · subst k; simp only [ite_true]
        by_cases e : b = lft
        · subst b; simpa using hy
        · have : b = rgt := by standardize with e; cases b <;> simp_all
          subst b; simp only [ite_eq_right e]; exact hz
      simp only [ite_eq_right e]
      refine ⟨by legal,rfl,?_,?_,?_⟩ <;> simp
    let a (p : Path n J) := if len p = 0 then x else w (head p j) (bit p) (tail p)
    have a0 : a nil = x := ite_eq_left len_nil
    have ac {p : Path n J} (u : len p < n) k b : a (cons k b p) = w k b p := by
      obtain ⟨l,h,g,e⟩ := cons_props u k j b
      have : len p+1 ≠ 0 := by standardize; omega
      unfold a; rw [l,ite_eq_right this,g,e,h]
    rw [m]
    suffices ∀ p, len p < t+1 →
        (∑ₑ j, a (snoc p j lft)) = a p ∧ ∀ j, a (snoc p j lft) = a (snoc p j rgt) by
      refine ⟨a,by legal,a0,?_,fun p l => (this p l).1,fun p l => (this p l).2⟩
      intro p l
      rcases cases_path p with rfl|⟨q,k,b,u,rfl⟩
      · rw [len_nil] at l; exact (tn'.ne l).elim
      rw [len_cons u] at l; rw [ac u,target_cons r u]
      obtain rfl := add_right_cancel l
      exact (hw k b).leaf q rfl
    intro p l
    rcases cases_path p with rfl|⟨q,k,b,u,rfl⟩
    · have : len (nil : Path n J) < n := len_nil ▸ nn
      simp only [snoc_nil,ac this,(hw _ _).nil,a0]
      rw [El.sum_eq_single j]; all_goals simp
    rw [len_cons u] at l
    have lt : len q < t := by standardize with l; omega
    have un : len q+1 < n := by standardize with lt tn; omega
    have cs k' b' : len (snoc q k' b') < n := len_snoc u k' b' ▸ un
    simp only [snoc_cons un,ac u,ac (cs _ _)]
    exact ⟨(hw k b).sum _ lt,(hw k b).fork _ lt⟩

open scoped Classical in
theorem game_mono (lX : Legal X) (t : ℕˢ) (i k : I)
    (h : ∀ p : Path n J, len p = t → X (target r p i) ≤ X (target r p k)) :
    game n r X t i ≤ game n r X t k := by
  rw [←leAt_top]
  intro x a; rw [mem_game n r X lX] at a ⊢
  obtain ⟨y,w⟩ := a
  exact ⟨y,w.lic,w.nil,fun p l => h p l (w.leaf p l),w.sum,w.fork⟩

open scoped Classical in
theorem game_stable (lX : Legal X) (t : ℕˢ) (i : I) (g : V ⟶ₕ V)
    (h : ∀ j, g.image (X j) ≤ X j) :
    g.image (game n r X t i) ≤ game n r X t i := by
  simp only [Hom.image_le] at h ⊢
  rw [←leAt_top]
  intro x a; rw [Hom.mem_preimage]
  rw [mem_game n r X lX] at a ⊢
  obtain ⟨y,w⟩ := a
  have ly := w.lic
  refine ⟨fun p => g (y p),by legal,congrArg _ w.nil,?_,?_,?_⟩
  · exact fun p l => Hom.mem_preimage.mp (h _ (w.leaf p l))
  · intro p l; rw [←g.apply_sum,w.sum p l]
  · exact fun p l j => congrArg _ (w.fork p l j)

open scoped Classical in
/-- The internal proposition that every step of the path `p` has letter `j`. -/
@[internal] def single (j : J) (p : Path n J) : Prop := ★(∀ x ∈ p.val, x.1 = j)

open scoped Classical in
theorem game_full [Nonempty J] (lX : Legal X) (t : ℕˢ) (tn : t ≤ n) (i : I)
    (h : ∀ p : Path n J, len p = t → X (target r p i) = ⊤) :
    game n r X t i = ⊤ := by
  rw [eq_top_iff, ←leAt_top]
  intro x _
  let j : J := Classical.ofNonempty
  have e (p : Path n J) (l : len p < t) k b : single n j (snoc p k b) ↔ single n j p ∧ k = j := by
    have u := l.trans_le tn
    generalize j = s
    standardize with u
    simp [u,or_imp,forall_and]
  rw [mem_game n r X lX]
  refine ⟨fun p => if single n j p then x else 0,by legal,ite_eq_left ?_,?_,?_,?_⟩
  · generalize j = s; standardize; simp
  · intro p l; simp [h p l]
  · intro p l; simp only [e p l]
    rw [El.sum_eq_single j]
    · simp
    intro k ne; simp [ne]
  · intro p l k; simp only [e p l]

end Tree
end OAI.NumberTheory.EllipticRank.SAM
