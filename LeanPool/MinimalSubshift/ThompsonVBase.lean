/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
module
public import LeanPool.MinimalSubshift.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

-- Modified by Lean Pool contributors for this port.
/-! # Prefix substitutions and the Cantor action of Thompson's group V -/
@[expose] public section
namespace MinimalSubshift
/-! ### Part 1: Cantor Space `ℕ → Bool` and Prefix Operations -/
/-- Cantor space as a sequence of bits indexed by the natural numbers. -/
abbrev Cantor : Type := ℕ → Bool
/-- Prepend one bit to a Cantor point. -/
def bcons (b : Bool) (η : Cantor) : Cantor
  | 0 => b
  | n + 1 => η n
/-- Drop the first bit of a Cantor point. -/
def btail (ξ : Cantor) : Cantor :=
  fun n => ξ (n + 1)
@[simp] lemma bcons_zero (b : Bool) (η : Cantor) : bcons b η 0 = b := rfl
@[simp] lemma bcons_succ (b : Bool) (η : Cantor) (n : ℕ) : bcons b η (n + 1) = η n := rfl
@[simp] lemma btail_bcons (b : Bool) (η : Cantor) : btail (bcons b η) = η := rfl
lemma bcons_head_tail (ξ : Cantor) : bcons (ξ 0) (btail ξ) = ξ := by
  funext n
  cases n <;> rfl
lemma bcons_inj {b₁ b₂ : Bool} {η₁ η₂ : Cantor} (h : bcons b₁ η₁ = bcons b₂ η₂) :
    b₁ = b₂ ∧ η₁ = η₂ :=
  ⟨congrFun h 0, congrArg btail h⟩
/-- Concatenate a finite bit word with a Cantor point. -/
def prepend : List Bool → Cantor → Cantor
  | [], η => η
  | b :: u, η => bcons b (prepend u η)
@[simp] lemma prepend_nil (η : Cantor) : prepend [] η = η := rfl
@[simp] lemma prepend_cons (b : Bool) (u : List Bool) (η : Cantor) :
    prepend (b :: u) η = bcons b (prepend u η) := rfl
lemma prepend_append (u v : List Bool) (η : Cantor) :
    prepend (u ++ v) η = prepend u (prepend v η) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ih]
lemma prepend_injective (u : List Bool) : Function.Injective (prepend u) := by
  induction u with
  | nil => intro _ _ h; exact h
  | cons b u ih =>
    intro η₁ η₂ h
    exact ih (bcons_inj h).2
/-- The first `n` bits of a Cantor point. -/
def takePrefix : ℕ → Cantor → List Bool
  | 0, _ => []
  | n + 1, ξ => ξ 0 :: takePrefix n (btail ξ)
/-- The tail after the first `n` bits of a Cantor point. -/
def dropPrefixN : ℕ → Cantor → Cantor
  | 0, ξ => ξ
  | n + 1, ξ => dropPrefixN n (btail ξ)
@[simp] lemma length_takePrefix (n : ℕ) (ξ : Cantor) : (takePrefix n ξ).length = n := by
  induction n generalizing ξ with
  | zero => rfl
  | succ n ih => simp [takePrefix, ih]
lemma prepend_takePrefix_dropPrefixN (n : ℕ) (ξ : Cantor) :
    prepend (takePrefix n ξ) (dropPrefixN n ξ) = ξ := by
  induction n generalizing ξ with
  | zero => rfl
  | succ n ih =>
    simp only [takePrefix, dropPrefixN, prepend_cons]
    rw [ih (btail ξ), bcons_head_tail]
@[simp] lemma takePrefix_prepend (u : List Bool) (η : Cantor) :
    takePrefix u.length (prepend u η) = u := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [takePrefix, ih]
@[simp] lemma dropPrefixN_prepend (u : List Bool) (η : Cantor) :
    dropPrefixN u.length (prepend u η) = η := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [dropPrefixN, ih]
lemma prepend_eq_prepend_of_le {u v : List Bool} {η₁ η₂ : Cantor}
    (hle : u.length ≤ v.length) (h : prepend u η₁ = prepend v η₂) :
    v = u ++ v.drop u.length ∧ η₁ = prepend (v.drop u.length) η₂ := by
  induction u generalizing v with
  | nil =>
    simp only [List.length_nil, List.drop_zero, List.nil_append, prepend_nil, true_and] at h ⊢
    exact h
  | cons b u ih =>
    cases v with
    | nil => simp at hle
    | cons c v =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hle
      simp only [prepend_cons] at h
      obtain ⟨rfl, htail⟩ := bcons_inj h
      obtain ⟨hv, hη⟩ := ih hle htail
      exact ⟨by simp [List.drop_succ_cons, ← hv], by simpa [List.drop_succ_cons] using hη⟩
lemma bcons_5 (ξ : Cantor) :
    bcons (ξ 0) (bcons (ξ 1) (bcons (ξ 2) (bcons (ξ 3) (bcons (ξ 4) (dropPrefixN 5 ξ))))) = ξ := by
  simpa [takePrefix, dropPrefixN, btail] using prepend_takePrefix_dropPrefixN 5 ξ
lemma eq_of_depth5 {f g : Cantor → Cantor}
    (h : ∀ (b0 b1 b2 b3 b4 : Bool) (η : Cantor),
      f (bcons b0 (bcons b1 (bcons b2 (bcons b3 (bcons b4 η))))) =
      g (bcons b0 (bcons b1 (bcons b2 (bcons b3 (bcons b4 η)))))) :
    f = g := by
  funext ξ
  rw [← bcons_5 ξ]
  exact h _ _ _ _ _ _
/-- The cylinder of Cantor points with a specified prefix. -/
def cyl (u : List Bool) : Set Cantor :=
  Set.range (prepend u)
/-- Match a finite prefix and return the remaining sequence if it matches. -/
def matchPrefix : List Bool → Cantor → Option Cantor
  | [], ξ => some ξ
  | b :: u, ξ => if ξ 0 == b then matchPrefix u (btail ξ) else none
@[simp] lemma matchPrefix_prepend (u : List Bool) (η : Cantor) :
    matchPrefix u (prepend u η) = some η := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [matchPrefix, ih]
lemma matchPrefix_eq_some_iff {u : List Bool} {ξ η : Cantor} :
    matchPrefix u ξ = some η ↔ prepend u η = ξ := by
  induction u generalizing ξ with
  | nil =>
    simp only [matchPrefix, Option.some.injEq, prepend_nil]
    exact eq_comm
  | cons b u ih =>
    simp only [matchPrefix, prepend_cons]
    cases hb : (ξ 0 == b)
    · simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro h
      have hb' : ξ 0 = b := (congrFun h 0).symm
      rw [beq_iff_eq.mpr hb'] at hb
      cases hb
    · simp only [↓reduceIte, ih]
      have hb' : ξ 0 = b := beq_iff_eq.mp hb
      constructor
      · intro h
        rw [h, ← hb', bcons_head_tail]
      · intro h
        exact (bcons_inj (h.trans (bcons_head_tail ξ).symm)).2
lemma matchPrefix_ne_none_iff {u : List Bool} {ξ : Cantor} :
    matchPrefix u ξ ≠ none ↔ ξ ∈ cyl u := by
  cases hm : matchPrefix u ξ with
  | none =>
    simp only [ne_eq, not_true_eq_false, false_iff]
    rintro ⟨η, rfl⟩
    simp at hm
  | some η =>
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
    exact ⟨η, matchPrefix_eq_some_iff.mp hm⟩
lemma matchPrefix_eq_some_dropPrefixN {u : List Bool} {ξ : Cantor} (h : matchPrefix u ξ ≠ none) :
    prepend u (dropPrefixN u.length ξ) = ξ := by
  obtain ⟨η, rfl⟩ := matchPrefix_ne_none_iff.mp h
  rw [dropPrefixN_prepend]
lemma matchPrefix_prepend_of_le (dom w : List Bool) (hle : dom.length ≤ w.length) (η : Cantor) :
    matchPrefix dom (prepend w η) =
      if dom == w.take dom.length then some (prepend (w.drop dom.length) η) else none := by
  induction dom generalizing w with
  | nil => simp [matchPrefix]
  | cons b dom ih =>
    cases w with
    | nil => simp at hle
    | cons c w =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hle
      cases b <;> cases c <;> simp [matchPrefix, ih w hle]
/-! ### Part 2: Thompson's Group `V` as a Subgroup of `Equiv.Perm Cantor` -/
/-- A permutation acts by fixed-depth prefix substitution. -/
def IsV (g : Equiv.Perm Cantor) : Prop :=
  ∃ N : ℕ, ∀ w : List Bool, w.length = N →
    ∃ v : List Bool, ∀ η : Cantor, g (prepend w η) = prepend v η
lemma isV_at_mono {g : Equiv.Perm Cantor} {N M : ℕ} (hNM : N ≤ M)
    (hN : ∀ w : List Bool, w.length = N →
      ∃ v : List Bool, ∀ η : Cantor, g (prepend w η) = prepend v η) :
    ∀ w : List Bool, w.length = M →
      ∃ v : List Bool, ∀ η : Cantor, g (prepend w η) = prepend v η := by
  intro w hw
  have htake : (w.take N).length = N := by simp [hw, hNM]
  obtain ⟨v, hv⟩ := hN (w.take N) htake
  refine ⟨v ++ w.drop N, fun η => ?_⟩
  have hw_eq : w = w.take N ++ w.drop N := (List.take_append_drop N w).symm
  conv_lhs => rw [hw_eq, prepend_append]
  rw [hv, prepend_append]
/-- All bit words of a prescribed length. -/
def wordsOfLen : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)
lemma mem_wordsOfLen_iff {n : ℕ} {w : List Bool} : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [wordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [ih.mp hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons b u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
        cases b
        · exact Or.inl ⟨u, ih.mpr hw, rfl⟩
        · exact Or.inr ⟨u, ih.mpr hw, rfl⟩
lemma isV_one : IsV 1 := by
  refine ⟨0, fun w hw => ⟨[], fun η => ?_⟩⟩
  rw [List.length_eq_zero_iff.mp hw]
  rfl
lemma isV_mul {g₁ g₂ : Equiv.Perm Cantor} (h₁ : IsV g₁) (h₂ : IsV g₂) : IsV (g₁ * g₂) := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  refine ⟨N₂ + N₁, fun w hw => ?_⟩
  have hlen2 : (w.take N₂).length = N₂ := by simp [hw]
  obtain ⟨v₂, hv₂⟩ := hN₂ (w.take N₂) hlen2
  let z := v₂ ++ w.drop N₂
  have hz_ge : N₁ ≤ z.length := by simp [z, hw]
  have hlen1 : (z.take N₁).length = N₁ := by simp [hz_ge]
  obtain ⟨v₁, hv₁⟩ := hN₁ (z.take N₁) hlen1
  refine ⟨v₁ ++ z.drop N₁, fun η => ?_⟩
  change g₁ (g₂ (prepend w η)) = prepend (v₁ ++ z.drop N₁) η
  have hw_eq : w = w.take N₂ ++ w.drop N₂ := (List.take_append_drop N₂ w).symm
  rw [hw_eq, prepend_append, hv₂, ← prepend_append]
  have hz_eq : v₂ ++ w.drop N₂ = z.take N₁ ++ z.drop N₁ := (List.take_append_drop N₁ z).symm
  rw [hz_eq, prepend_append, hv₁, prepend_append]
lemma le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | htl
    · exact Nat.le_max_left x _
    · exact Nat.le_trans (ih htl) (Nat.le_max_right a _)
lemma perm_apply_inv_self {α : Type*} (g : Equiv.Perm α) (x : α) : g (g⁻¹ x) = x :=
  g.apply_symm_apply x
lemma perm_inv_apply_self {α : Type*} (g : Equiv.Perm α) (x : α) : g⁻¹ (g x) = x :=
  g.symm_apply_apply x
lemma isV_inv {g : Equiv.Perm Cantor} (hg : IsV g) : IsV g⁻¹ := by
  obtain ⟨N, hN⟩ := hg
  classical
  let outWord : {w : List Bool // w.length = N} → List Bool :=
    fun w => Classical.choose (hN w.val w.property)
  have hout : ∀ (w : {w : List Bool // w.length = N}) (η : Cantor),
      g (prepend w.val η) = prepend (outWord w) η :=
    fun w => Classical.choose_spec (hN w.val w.property)
  let lens : List ℕ :=
    (wordsOfLen N).attach.map fun u => (outWord ⟨u.val, mem_wordsOfLen_iff.mp u.property⟩).length
  let M : ℕ := lens.foldr max 0
  refine ⟨M, fun z hz => ?_⟩
  let ξ₀ : Cantor := prepend z (fun _ => false)
  let w₀ : List Bool := takePrefix N (g⁻¹ ξ₀)
  let η₀ : Cantor := dropPrefixN N (g⁻¹ ξ₀)
  have hw₀ : w₀.length = N := length_takePrefix N _
  have hw₀_mem : w₀ ∈ wordsOfLen N := mem_wordsOfLen_iff.mpr hw₀
  let v₀ : List Bool := outWord ⟨w₀, hw₀⟩
  have hv₀_le : v₀.length ≤ M := by
    apply le_foldr_max
    simp only [lens, List.mem_map, List.mem_attach, true_and]
    exact ⟨⟨w₀, hw₀_mem⟩, rfl⟩
  have heq : prepend v₀ η₀ = prepend z (fun _ => false) := by
    rw [← hout ⟨w₀, hw₀⟩ η₀]
    change g (prepend (takePrefix N (g⁻¹ ξ₀)) (dropPrefixN N (g⁻¹ ξ₀))) = ξ₀
    rw [prepend_takePrefix_dropPrefixN]
    exact perm_apply_inv_self g ξ₀
  obtain ⟨hz_eq, _⟩ := prepend_eq_prepend_of_le (hz ▸ hv₀_le) heq
  refine ⟨w₀ ++ z.drop v₀.length, fun η => ?_⟩
  apply g.injective
  rw [perm_apply_inv_self, prepend_append, hout ⟨w₀, hw₀⟩, ← prepend_append, ← hz_eq]
/-- Thompson's group of prefix-substitution permutations of Cantor space. -/
def V : Subgroup (Equiv.Perm Cantor) where
  carrier := {g | IsV g}
  one_mem' := isV_one
  mul_mem' := isV_mul
  inv_mem' := isV_inv
@[simp] lemma V_mul_apply (a b : ↥V) (ξ : Cantor) : (a * b).val ξ = a.val (b.val ξ) := rfl
@[simp] lemma V_one_apply (ξ : Cantor) : (1 : ↥V).val ξ = ξ := rfl
lemma V_apply_inv_self (g : ↥V) (ξ : Cantor) : g.val (g⁻¹.val ξ) = ξ := g.val.apply_symm_apply ξ
lemma V_inv_apply_self (g : ↥V) (ξ : Cantor) : g⁻¹.val (g.val ξ) = ξ := g.val.symm_apply_apply ξ
/-! ### Part 3: Concrete Table Builder, Fast Word-Chain Evaluator, and `swapWords` -/
/-- Apply the first matching prefix substitution to a Cantor point. -/
def evalTable : List (List Bool × List Bool) → Cantor → Cantor
  | [], ξ => ξ
  | (dom, ran) :: rest, ξ =>
      match matchPrefix dom ξ with
      | some η => prepend ran η
      | none => evalTable rest ξ
/-- Apply a prefix substitution to a word long enough to determine a match. -/
def evalTableWord : List (List Bool × List Bool) → List Bool → List Bool
  | [], w => w
  | (dom, ran) :: rest, w =>
      if dom == w.take dom.length then ran ++ w.drop dom.length else evalTableWord rest w
/-- Reverse the domain and image words in each row of the table. -/
def swapTable (T : List (List Bool × List Bool)) : List (List Bool × List Bool) :=
  T.map fun p => (p.2, p.1)
lemma evalTable_prepend_of_le (T : List (List Bool × List Bool)) (w : List Bool)
    (hT : ∀ p ∈ T, p.1.length ≤ w.length) (η : Cantor) :
    evalTable T (prepend w η) = prepend (evalTableWord T w) η := by
  induction T with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨dom, ran⟩
    have hdom : dom.length ≤ w.length := hT (dom, ran) List.mem_cons_self
    have hrest : ∀ p ∈ rest, p.1.length ≤ w.length :=
      fun p hp => hT p (List.mem_cons_of_mem _ hp)
    simp only [evalTable, evalTableWord, matchPrefix_prepend_of_le dom w hdom η]
    cases h : (dom == w.take dom.length)
    · simp [ih hrest]
    · simp [prepend_append]
/-- Linear-time word prefix matcher (`some (some rem)` = matched, `some none` = mismatched,
`none` = word too short). -/
def matchWord : List Bool → List Bool → Option (Option (List Bool))
  | [], w => some (some w)
  | _ :: _, [] => none
  | b :: dom, c :: w => if c == b then matchWord dom w else some none
lemma matchWord_sound (dom w : List Bool) (η : Cantor) :
    (∀ rem, matchWord dom w = some (some rem) →
      matchPrefix dom (prepend w η) = some (prepend rem η)) ∧
    (matchWord dom w = some none → matchPrefix dom (prepend w η) = none) := by
  induction dom generalizing w with
  | nil =>
    simp [matchWord, matchPrefix]
  | cons b dom ih =>
    cases w with
    | nil => simp [matchWord]
    | cons c w =>
      cases b <;> cases c
      · exact ih w
      · simp [matchWord, matchPrefix]
      · simp [matchWord, matchPrefix]
      · exact ih w
/-- Evaluate a table on a word, returning none if the word is too short to decide. -/
def evalWord : List (List Bool × List Bool) → List Bool → Option (List Bool)
  | [], w => some w
  | (dom, ran) :: rest, w =>
      match matchWord dom w with
      | some (some rem) => some (ran ++ rem)
      | some none => evalWord rest w
      | none => none
lemma evalWord_sound (T : List (List Bool × List Bool)) (w out : List Bool)
    (h : evalWord T w = some out) (η : Cantor) :
    evalTable T (prepend w η) = prepend out η := by
  induction T with
  | nil =>
    simp only [evalWord, Option.some.injEq] at h
    subst h
    rfl
  | cons p rest ih =>
    rcases p with ⟨dom, ran⟩
    simp only [evalWord] at h
    rcases hm : matchWord dom w with _ | (_ | rem)
    · rw [hm] at h; simp at h
    · rw [hm] at h
      have hnone := (matchWord_sound dom w η).2 hm
      simp [evalTable, hnone, ih h]
    · rw [hm] at h
      simp only [Option.some.injEq] at h
      subst h
      have hsome := (matchWord_sound dom w η).1 rem hm
      simp [evalTable, hsome, prepend_append]
/-- Compose the Cantor maps of a list of prefix tables. -/
def evalChainFun : List (List (List Bool × List Bool)) → Cantor → Cantor
  | [], ξ => ξ
  | T :: Ts, ξ => evalTable T (evalChainFun Ts ξ)
/-- Apply a chain of tables to a finite word, failing if a prefix is too short. -/
def evalChainWord : List (List (List Bool × List Bool)) → List Bool → Option (List Bool)
  | [], w => some w
  | T :: Ts, w =>
      match evalChainWord Ts w with
      | some w' => evalWord T w'
      | none => none
lemma evalChainWord_sound (Ts : List (List (List Bool × List Bool))) (w out : List Bool)
    (h : evalChainWord Ts w = some out) (η : Cantor) :
    evalChainFun Ts (prepend w η) = prepend out η := by
  induction Ts generalizing out with
  | nil =>
    simp only [evalChainWord, Option.some.injEq] at h
    subst h; rfl
  | cons T Ts ih =>
    simp only [evalChainWord] at h
    rcases hm : evalChainWord Ts w with _ | w'
    · rw [hm] at h; simp at h
    · rw [hm] at h
      simp only [evalChainFun, ih w' hm]
      exact evalWord_sound T w' out h η
/-- Check agreement of two table compositions on every word of length `N`. -/
def checkChainsEq (N : ℕ) (Ts₁ Ts₂ : List (List (List Bool × List Bool))) : Bool :=
  (wordsOfLen N).all fun w =>
    match evalChainWord Ts₁ w, evalChainWord Ts₂ w with
    | some o₁, some o₂ => o₁ == o₂
    | _, _ => false
lemma evalChainFun_eq_of_check (N : ℕ) (Ts₁ Ts₂ : List (List (List Bool × List Bool)))
    (h : checkChainsEq N Ts₁ Ts₂ = true) :
    evalChainFun Ts₁ = evalChainFun Ts₂ := by
  funext ξ
  let w := takePrefix N ξ
  let η := dropPrefixN N ξ
  have hw : w ∈ wordsOfLen N := mem_wordsOfLen_iff.mpr (length_takePrefix N ξ)
  have hall := List.all_eq_true.mp h w hw
  rcases h1 : evalChainWord Ts₁ w with _ | o₁
  · rw [h1] at hall; simp at hall
  · rcases h2 : evalChainWord Ts₂ w with _ | o₂
    · rw [h1, h2] at hall; simp at hall
    · rw [h1, h2] at hall
      have ho : o₁ = o₂ := beq_iff_eq.mp hall
      rw [← prepend_takePrefix_dropPrefixN N ξ, evalChainWord_sound Ts₁ w o₁ h1 η,
        evalChainWord_sound Ts₂ w o₂ h2 η, ho]
/-- Build a Thompson element using kernel-checked inverse laws at the chosen prefix depth. -/
def mkTableV (depth : ℕ) (T : List (List Bool × List Bool))
    (h_dom : ∀ p ∈ T, p.1.length ≤ depth)
    (h_li : checkChainsEq depth [swapTable T, T] [] = true)
    (h_ri : checkChainsEq depth [T, swapTable T] [] = true) : ↥V :=
  ⟨{ toFun := evalTable T
     invFun := evalTable (swapTable T)
     left_inv := fun ξ => congrFun (evalChainFun_eq_of_check depth [swapTable T, T] [] h_li) ξ
     right_inv := fun ξ => congrFun (evalChainFun_eq_of_check depth [T, swapTable T] [] h_ri) ξ },
   ⟨depth, fun w hw => ⟨evalTableWord T w, fun η =>
     evalTable_prepend_of_le T w (fun p hp => hw ▸ h_dom p hp) η⟩⟩⟩
/-- Build a Thompson element from a prefix table checked at depth five. -/
abbrev mkTableV5 (T : List (List Bool × List Bool))
    (hdom : ∀ p ∈ T, p.1.length ≤ 5)
    (hleft : checkChainsEq 5 [swapTable T, T] [] = true)
    (hright : checkChainsEq 5 [T, swapTable T] [] = true) : ↥V :=
  mkTableV 5 T hdom hleft hright
lemma v_ext_depth5 {a b : ↥V}
    (h : ∀ (b0 b1 b2 b3 b4 : Bool) (η : Cantor),
      a.val (bcons b0 (bcons b1 (bcons b2 (bcons b3 (bcons b4 η))))) =
      b.val (bcons b0 (bcons b1 (bcons b2 (bcons b3 (bcons b4 η)))))) :
    a = b := by
  apply Subtype.ext
  apply Equiv.ext
  exact congrFun (eq_of_depth5 h)
/-- Exchange equal-length prefix cylinders and fix their complement. -/
def swapWordsFun (p q : List Bool) (ξ : Cantor) : Cantor :=
  if p = q then ξ
  else match matchPrefix p ξ with
    | some η => prepend q η
    | none => match matchPrefix q ξ with
      | some η => prepend p η
      | none => ξ
lemma swapWordsFun_prepend_eq_len {p q w : List Bool}
    (hpq : p.length = q.length) (hw : w.length = p.length) (η : Cantor) :
    swapWordsFun p q (prepend w η) =
      prepend (if p = q then w else if p = w then q else if q = w then p else w) η := by
  have hp_le : p.length ≤ w.length := by omega
  have hq_le : q.length ≤ w.length := by omega
  have htake_p : w.take p.length = w := List.take_of_length_le (by omega)
  have hdrop_p : w.drop p.length = [] := List.drop_eq_nil_of_le (by omega)
  have htake_q : w.take q.length = w := List.take_of_length_le (by omega)
  have hdrop_q : w.drop q.length = [] := List.drop_eq_nil_of_le (by omega)
  unfold swapWordsFun
  by_cases hpq' : p = q
  · simp [hpq']
  · simp only [hpq', ↓reduceIte, matchPrefix_prepend_of_le p w hp_le η,
      matchPrefix_prepend_of_le q w hq_le η, htake_p, hdrop_p, htake_q, hdrop_q, prepend_nil]
    by_cases hpw : p = w
    · subst hpw; simp
    · have hpw_b : (p == w) = false := beq_eq_false_iff_ne.mpr hpw
      simp only [hpw_b, Bool.false_eq_true, ↓reduceIte, hpw]
      by_cases hqw : q = w
      · subst hqw; simp
      · have hqw_b : (q == w) = false := beq_eq_false_iff_ne.mpr hqw
        simp [hqw, hqw_b]
lemma swapWordsFun_involutive {p q : List Bool} (hpq : p.length = q.length) (ξ : Cantor) :
    swapWordsFun p q (swapWordsFun p q ξ) = ξ := by
  let w := takePrefix p.length ξ
  let η := dropPrefixN p.length ξ
  have hw : w.length = p.length := length_takePrefix _ _
  have hξ : ξ = prepend w η := (prepend_takePrefix_dropPrefixN p.length ξ).symm
  rw [hξ, swapWordsFun_prepend_eq_len hpq hw]
  split_ifs with h1 h2 h3
  · rw [swapWordsFun_prepend_eq_len hpq hw]
    simp [h1]
  · rw [swapWordsFun_prepend_eq_len hpq hpq.symm]
    have hwq : ¬ w = q := h2 ▸ h1
    simp [h2, hwq]
  · rw [swapWordsFun_prepend_eq_len hpq rfl]
    simp [h2, h3]
  · rw [swapWordsFun_prepend_eq_len hpq hw]
    simp [h2, h3]
/-- The Thompson permutation exchanging two equal-length prefix cylinders. -/
def swapWords (p q : List Bool) (hpq : p.length = q.length) : ↥V :=
  ⟨{ toFun := swapWordsFun p q
     invFun := swapWordsFun p q
     left_inv := swapWordsFun_involutive hpq
     right_inv := swapWordsFun_involutive hpq },
   ⟨p.length, fun w hw => ⟨if p = q then w else if p = w then q else if q = w then p else w,
     fun η => swapWordsFun_prepend_eq_len hpq hw η⟩⟩⟩
lemma swapWords_prepend_left (p q : List Bool) (hpq : p.length = q.length) (η : Cantor) :
    (swapWords p q hpq).val (prepend p η) = prepend q η := by
  change swapWordsFun p q (prepend p η) = prepend q η
  rw [swapWordsFun_prepend_eq_len hpq rfl]
  by_cases hpq' : p = q <;> simp [hpq']
/-! ### Part 4: Explicit Generators and Witnesses in `V` -/
/-- The prefix substitution table for `xZero`. -/
def xZeroTable : List (List Bool × List Bool) :=
  [([false, false], [false]), ([false, true], [true, false]), ([true], [true, true])]
/-- The first standard tree-rotation generator in the given prefix coordinates. -/
def x₀ : ↥V := mkTableV 2 xZeroTable (by decide) (by decide) (by decide)
lemma x0_apply (ξ : Cantor) : x₀.val ξ = evalTable xZeroTable ξ := rfl
lemma x0_inv_apply (ξ : Cantor) : (x₀⁻¹).val ξ = evalTable (swapTable xZeroTable) ξ := rfl
/-- The prefix substitution table for `xOne`. -/
def xOneTable : List (List Bool × List Bool) :=
  [([false], [false]), ([true, false, false], [true, false]),
   ([true, false, true], [true, true, false]), ([true, true], [true, true, true])]
/-- The restriction of the first tree rotation to the right branch. -/
def x₁ : ↥V := mkTableV 3 xOneTable (by decide) (by decide) (by decide)
lemma x1_apply (ξ : Cantor) : x₁.val ξ = evalTable xOneTable ξ := rfl
lemma x1_inv_apply (ξ : Cantor) : (x₁⁻¹).val ξ = evalTable (swapTable xOneTable) ξ := rfl
/-- The prefix substitution table for `tau`. -/
def tauTable : List (List Bool × List Bool) := [([false], [true]), ([true], [false])]
/-- The permutation exchanging the two first-level cylinders. -/
def τ : ↥V := mkTableV 1 tauTable (by decide) (by decide) (by decide)
lemma tau_apply (ξ : Cantor) : τ.val ξ = evalTable tauTable ξ := rfl
lemma tau_inv_apply (ξ : Cantor) : (τ⁻¹).val ξ = evalTable (swapTable tauTable) ξ := rfl
/-- The prefix substitution table for `piOne`. -/
def piOneTable : List (List Bool × List Bool) :=
  [([false], [false]), ([true, false], [true, true]), ([true, true], [true, false])]
/-- The permutation exchanging the two children of the right branch. -/
def π₁ : ↥V := mkTableV 2 piOneTable (by decide) (by decide) (by decide)
lemma pi1_apply (ξ : Cantor) : π₁.val ξ = evalTable piOneTable ξ := rfl
lemma pi1_inv_apply (ξ : Cantor) : (π₁⁻¹).val ξ = evalTable (swapTable piOneTable) ξ := rfl
/-- The prefix substitution table for `tOne`. -/
def tOneTable : List (List Bool × List Bool) :=
  [([false], [true, false]), ([true, false], [false]), ([true, true], [true, true])]
/-- The permutation exchanging the first two cylinders of the three-leaf right comb. -/
def t₁ : ↥V := mkTableV 2 tOneTable (by decide) (by decide) (by decide)
lemma t1_apply (ξ : Cantor) : t₁.val ξ = evalTable tOneTable ξ := rfl
lemma t1_inv_apply (ξ : Cantor) : (t₁⁻¹).val ξ = evalTable (swapTable tOneTable) ξ := rfl
/-- The prefix substitution table for `sOne`. -/
def sOneTable : List (List Bool × List Bool) :=
  [([false], [false]), ([true, false], [true, true, false]),
   ([true, true, false], [true, false]), ([true, true, true], [true, true, true])]
/-- The right-branch lift of the first transposition of the right comb. -/
def s₁ : ↥V := mkTableV 3 sOneTable (by decide) (by decide) (by decide)
lemma s1_apply (ξ : Cantor) : s₁.val ξ = evalTable sOneTable ξ := rfl
lemma s1_inv_apply (ξ : Cantor) : (s₁⁻¹).val ξ = evalTable (swapTable sOneTable) ξ := rfl
/-- The list of six generators used for Thompson's group. -/
def thompsonGenerators : List ↥V := [x₀, x₁, τ, π₁, t₁, s₁]
/-- The underlying set of the six specified Thompson generators. -/
def thompsonGeneratorSet : Set ↥V := {g | g ∈ thompsonGenerators}
/-- The prefix substitution table for `alphaZero`. -/
def alphaZeroTable : List (List Bool × List Bool) :=
  [([false], [false, false]), ([true, false], [false, true]), ([true, true], [true])]
/-- The permutation sending the left cylinder to the cylinder with prefix 00. -/
def α₀ : ↥V := mkTableV 2 alphaZeroTable (by decide) (by decide) (by decide)
lemma a0_apply (ξ : Cantor) : α₀.val ξ = evalTable alphaZeroTable ξ := rfl
lemma a0_inv_apply (ξ : Cantor) : (α₀⁻¹).val ξ = evalTable (swapTable alphaZeroTable) ξ := rfl
/-- The prefix substitution table for `alphaOne`. -/
def alphaOneTable : List (List Bool × List Bool) :=
  [([false], [false, true]), ([true, false], [false, false]), ([true, true], [true])]
/-- The permutation sending the left cylinder to the cylinder with prefix 01. -/
def α₁ : ↥V := mkTableV 2 alphaOneTable (by decide) (by decide) (by decide)
lemma a1_apply (ξ : Cantor) : α₁.val ξ = evalTable alphaOneTable ξ := rfl
lemma a1_inv_apply (ξ : Cantor) : (α₁⁻¹).val ξ = evalTable (swapTable alphaOneTable) ξ := rfl
/-- The prefix substitution table for `pingPongAlpha`. -/
def pingPongAlphaTable : List (List Bool × List Bool) :=
  [([false, false, false], [false, false, true, false, false]),
   ([false, false, true], [false, false, true, false, true]),
   ([true, false], [false, false, true, true, false]),
   ([true, true], [false, false, true, true, true]),
   ([false, true, false, false], [false, false, false]),
   ([false, true, false, true], [false, true]),
   ([false, true, true, false], [true, false]),
   ([false, true, true, true], [true, true])]
/-- The first generator of the ping-pong free subgroup. -/
def pingPongAlpha : ↥V := mkTableV5 pingPongAlphaTable (by decide) (by decide) (by decide)
lemma alpha_pp_apply (ξ : Cantor) : pingPongAlpha.val ξ = evalTable pingPongAlphaTable ξ := rfl
lemma alpha_pp_inv_apply (ξ : Cantor) :
    (pingPongAlpha⁻¹).val ξ = evalTable (swapTable pingPongAlphaTable) ξ := rfl
/-- The prefix substitution table for `pingPongBeta`. -/
def pingPongBetaTable : List (List Bool × List Bool) :=
  [([false, false, false], [true, false, false, false]),
   ([false, false, true], [true, false, false, true]),
   ([false, true], [true, false, true, false]),
   ([true, false], [true, false, true, true]),
   ([true, true, false, false], [false, false, false]),
   ([true, true, false, true], [false, false, true]),
   ([true, true, true, false], [false, true]),
   ([true, true, true, true], [true, true])]
/-- The second generator of the ping-pong free subgroup. -/
def pingPongBeta : ↥V := mkTableV 4 pingPongBetaTable (by decide) (by decide) (by decide)
lemma beta_pp_apply (ξ : Cantor) : pingPongBeta.val ξ = evalTable pingPongBetaTable ξ := rfl
lemma beta_pp_inv_apply (ξ : Cantor) :
    (pingPongBeta⁻¹).val ξ = evalTable (swapTable pingPongBetaTable) ξ := rfl
/-- The prefix substitution table for `impulseLeft`. -/
def impulseLeftTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [false, false, false, false, true]),
   ([false, false, false, false, true], [false, false, false, false, false]),
   ([false, false, false, true], [false, false, false, true]),
   ([false, false, true], [false, false, true]),
   ([false, true], [false, true]),
   ([true], [true])]
/-- The first local transposition used to produce a nontrivial commutator. -/
def impulseLeft : ↥V := mkTableV5 impulseLeftTable (by decide) (by decide) (by decide)
lemma v_imp_apply (ξ : Cantor) : impulseLeft.val ξ = evalTable impulseLeftTable ξ := rfl
lemma v_imp_inv_apply (ξ : Cantor) :
    (impulseLeft⁻¹).val ξ = evalTable (swapTable impulseLeftTable) ξ := rfl
/-- The prefix substitution table for `impulseRight`. -/
def impulseRightTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [false, false, false, false, false]),
   ([false, false, false, false, true], [false, false, false, true, false]),
   ([false, false, false, true, false], [false, false, false, false, true]),
   ([false, false, false, true, true], [false, false, false, true, true]),
   ([false, false, true], [false, false, true]),
   ([false, true], [false, true]),
   ([true], [true])]
/-- The second local transposition used to produce a nontrivial commutator. -/
def impulseRight : ↥V := mkTableV5 impulseRightTable (by decide) (by decide) (by decide)
lemma u_imp_apply (ξ : Cantor) : impulseRight.val ξ = evalTable impulseRightTable ξ := rfl
lemma u_imp_inv_apply (ξ : Cantor) :
    (impulseRight⁻¹).val ξ = evalTable (swapTable impulseRightTable) ξ := rfl
/-- The commutator of the two transpositions in the wandering cylinder. -/
def c₃ : ↥V := impulseLeft * impulseRight * impulseLeft⁻¹ * impulseRight⁻¹
/-- The prefix substitution table for the cycle on `00000`, `00010`, and `00001`
(Le's upstream Lean file `ThompsonVBase.lean`, `T_c3`). -/
def threeCycleTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [false, false, false, true, false]),
   ([false, false, false, true, false], [false, false, false, false, true]),
   ([false, false, false, false, true], [false, false, false, false, false]),
   ([false, false, false, true, true], [false, false, false, true, true]),
   ([false, false, true], [false, false, true]),
   ([false, true], [false, true]),
   ([true], [true])]
/-- The prefix-table presentation of the local three-cycle. -/
def cycleFromTable : ↥V := mkTableV5 threeCycleTable (by decide) (by decide) (by decide)
lemma c3_tbl_apply (ξ : Cantor) : cycleFromTable.val ξ = evalTable threeCycleTable ξ := rfl
lemma c3_tbl_inv_apply (ξ : Cantor) :
    (cycleFromTable⁻¹).val ξ = evalTable (swapTable threeCycleTable) ξ := rfl
lemma c3_eq_tbl : c₃ = cycleFromTable := by
  apply Subtype.ext; apply Equiv.ext
  exact congrFun (evalChainFun_eq_of_check 5
    [impulseLeftTable, impulseRightTable, swapTable impulseLeftTable, swapTable
     impulseRightTable] [threeCycleTable] (by decide))
lemma c3_ne_one : c₃ ≠ 1 := by
  intro h
  let z : Cantor := fun _ => false
  have hval : (c₃.val z) 3 = ((1 : ↥V).val z) 3 := by rw [h]
  have hlhs : (c₃.val z) 3 = true := by
    rw [c3_eq_tbl, ← bcons_5 z, c3_tbl_apply]
    rfl
  exact Bool.false_ne_true (hlhs ▸ hval).symm
/-! ### Part 5: Branch Embeddings `ι₀`, `ι₁` -/
/-- Apply a permutation inside one first-level branch and fix the other. -/
def iotaBitPerm (bit : Bool) (g : Equiv.Perm Cantor) : Equiv.Perm Cantor where
  toFun ξ := if ξ 0 == bit then bcons bit (g (btail ξ)) else ξ
  invFun ξ := if ξ 0 == bit then bcons bit (g⁻¹ (btail ξ)) else ξ
  left_inv ξ := by
    cases h0 : ξ 0 <;> cases bit
    · simp [perm_inv_apply_self, ← h0, bcons_head_tail]
    · simp [h0]
    · simp [h0]
    · simp [perm_inv_apply_self, ← h0, bcons_head_tail]
  right_inv ξ := by
    cases h0 : ξ 0 <;> cases bit
    · simp [← h0, bcons_head_tail]
    · simp [h0]
    · simp [h0]
    · simp [← h0, bcons_head_tail]
lemma isV_iotaBitPerm (bit : Bool) {g : Equiv.Perm Cantor} (hg : IsV g) :
    IsV (iotaBitPerm bit g) := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨N + 1, fun w hw => ?_⟩
  cases w with
  | nil => simp at hw
  | cons b u =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hw
    obtain ⟨v, hv⟩ := hN u hw
    cases hbb : (b == bit)
    · refine ⟨b :: u, fun η => ?_⟩
      change (if (bcons b (prepend u η)) 0 == bit then bcons bit (g (btail (bcons b (prepend u η))))
        else bcons b (prepend u η)) = bcons b (prepend u η)
      simp [hbb]
    · have hbb' : b = bit := beq_iff_eq.mp hbb
      refine ⟨bit :: v, fun η => ?_⟩
      change (if (bcons b (prepend u η)) 0 == bit then bcons bit (g (btail (bcons b (prepend u η))))
        else bcons b (prepend u η)) = bcons bit (prepend v η)
      simp [hbb', hv]
/-- The embedding of Thompson's group supported on the left branch. -/
def ι₀ : ↥V →* ↥V where
  toFun g := ⟨iotaBitPerm false g.val, isV_iotaBitPerm false g.property⟩
  map_one' := by
    apply Subtype.ext; apply Equiv.ext; intro ξ
    change (if ξ 0 == false then bcons false (btail ξ) else ξ) = ξ
    cases h0 : ξ 0 <;> simp [← h0, bcons_head_tail]
  map_mul' g₁ g₂ := by
    apply Subtype.ext; apply Equiv.ext; intro ξ
    change (if ξ 0 == false then bcons false (g₁.val (g₂.val (btail ξ))) else ξ) = _
    cases h0 : ξ 0 <;> simp [iotaBitPerm, h0]
/-- The embedding of Thompson's group supported on the right branch. -/
def ι₁ : ↥V →* ↥V where
  toFun g := ⟨iotaBitPerm true g.val, isV_iotaBitPerm true g.property⟩
  map_one' := by
    apply Subtype.ext; apply Equiv.ext; intro ξ
    change (if ξ 0 == true then bcons true (btail ξ) else ξ) = ξ
    cases h0 : ξ 0 <;> simp [← h0, bcons_head_tail]
  map_mul' g₁ g₂ := by
    apply Subtype.ext; apply Equiv.ext; intro ξ
    change (if ξ 0 == true then bcons true (g₁.val (g₂.val (btail ξ))) else ξ) = _
    cases h0 : ξ 0 <;> simp [iotaBitPerm, h0]
lemma iota0_apply (g : ↥V) (ξ : Cantor) :
    (ι₀ g).val ξ = if ξ 0 == false then bcons false (g.val (btail ξ)) else ξ := rfl
lemma iota1_apply (g : ↥V) (ξ : Cantor) :
    (ι₁ g).val ξ = if ξ 0 == true then bcons true (g.val (btail ξ)) else ξ := rfl
/-- Extend a prefix table by identity on the left and substitution on the right. -/
def iota1Table (T : List (List Bool × List Bool)) : List (List Bool × List Bool) :=
  ([false], [false]) :: T.map fun p => (true :: p.1, true :: p.2)
lemma evalTable_map_cons_true (T : List (List Bool × List Bool)) (η : Cantor) :
    evalTable (T.map fun p => (true :: p.1, true :: p.2)) (bcons true η) =
      bcons true (evalTable T η) := by
  induction T with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨dom, ran⟩
    simp only [List.map_cons, evalTable, matchPrefix, bcons_zero, BEq.rfl, ↓reduceIte, btail_bcons]
    cases matchPrefix dom η with
    | none => exact ih
    | some ζ => rfl
lemma evalTable_iota1Table (T : List (List Bool × List Bool)) (ξ : Cantor) :
    evalTable (iota1Table T) ξ =
      if ξ 0 == true then bcons true (evalTable T (btail ξ)) else ξ := by
  conv_lhs => rw [← bcons_head_tail ξ]
  cases h0 : ξ 0
  · exact bcons_head_tail ξ ▸ by rw [h0]; rfl
  · change evalTable (T.map fun p => (true :: p.1, true :: p.2)) (bcons true (btail ξ)) =
      bcons true (evalTable T (btail ξ))
    exact evalTable_map_cons_true T (btail ξ)
lemma iota1_x0 : ι₁ x₀ = x₁ := by
  apply Subtype.ext; apply Equiv.ext; intro ξ
  rw [iota1_apply, x0_apply, ← evalTable_iota1Table, x1_apply]
  exact congrFun (evalChainFun_eq_of_check 3 [iota1Table xZeroTable] [xOneTable] (by decide)) ξ
lemma iota1_x1 : ι₁ x₁ = x₀ * x₁ * x₀⁻¹ := by
  apply Subtype.ext; apply Equiv.ext; intro ξ
  rw [iota1_apply, x1_apply, ← evalTable_iota1Table]
  exact congrFun (evalChainFun_eq_of_check 4
    [iota1Table xOneTable] [xZeroTable, xOneTable, swapTable xZeroTable] (by decide)) ξ
lemma iota1_tau : ι₁ τ = π₁ := by
  apply Subtype.ext; apply Equiv.ext; intro ξ
  rw [iota1_apply, tau_apply, ← evalTable_iota1Table, pi1_apply]
  exact congrFun (evalChainFun_eq_of_check 2 [iota1Table tauTable] [piOneTable] (by decide)) ξ
lemma iota1_pi1 : ι₁ π₁ = x₀ * π₁ * x₀⁻¹ := by
  apply Subtype.ext; apply Equiv.ext; intro ξ
  rw [iota1_apply, pi1_apply, ← evalTable_iota1Table]
  exact congrFun (evalChainFun_eq_of_check 3
    [iota1Table piOneTable] [xZeroTable, piOneTable, swapTable xZeroTable] (by decide)) ξ
lemma iota1_t1 : ι₁ t₁ = s₁ := by
  apply Subtype.ext; apply Equiv.ext; intro ξ
  rw [iota1_apply, t1_apply, ← evalTable_iota1Table, s1_apply]
  exact congrFun (evalChainFun_eq_of_check 3 [iota1Table tOneTable] [sOneTable] (by decide)) ξ
lemma iota1_s1 : ι₁ s₁ = x₀ * s₁ * x₀⁻¹ := by
  apply Subtype.ext; apply Equiv.ext; intro ξ
  rw [iota1_apply, s1_apply, ← evalTable_iota1Table]
  exact congrFun (evalChainFun_eq_of_check 4
    [iota1Table sOneTable] [xZeroTable, sOneTable, swapTable xZeroTable] (by decide)) ξ
lemma x0_mem_SV : x₀ ∈ Subgroup.closure thompsonGeneratorSet :=
  Subgroup.subset_closure (by simp [thompsonGeneratorSet, thompsonGenerators])
lemma x1_mem_SV : x₁ ∈ Subgroup.closure thompsonGeneratorSet :=
  Subgroup.subset_closure (by simp [thompsonGeneratorSet, thompsonGenerators])
lemma tau_mem_SV : τ ∈ Subgroup.closure thompsonGeneratorSet :=
  Subgroup.subset_closure (by simp [thompsonGeneratorSet, thompsonGenerators])
lemma pi1_mem_SV : π₁ ∈ Subgroup.closure thompsonGeneratorSet :=
  Subgroup.subset_closure (by simp [thompsonGeneratorSet, thompsonGenerators])
lemma t1_mem_SV : t₁ ∈ Subgroup.closure thompsonGeneratorSet :=
  Subgroup.subset_closure (by simp [thompsonGeneratorSet, thompsonGenerators])
lemma s1_mem_SV : s₁ ∈ Subgroup.closure thompsonGeneratorSet :=
  Subgroup.subset_closure (by simp [thompsonGeneratorSet, thompsonGenerators])
lemma iota1_mem_closure_SV {g : ↥V} (hg : g ∈ Subgroup.closure thompsonGeneratorSet) :
    ι₁ g ∈ Subgroup.closure thompsonGeneratorSet := by
  have hle : Subgroup.closure thompsonGeneratorSet ≤
      (Subgroup.closure thompsonGeneratorSet).comap ι₁ := by
    rw [Subgroup.closure_le]
    intro s hs
    simp only [thompsonGeneratorSet, thompsonGenerators, Set.mem_ofPred_eq, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    change ι₁ s ∈ Subgroup.closure thompsonGeneratorSet
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [iota1_x0]; exact x1_mem_SV
    · rw [iota1_x1]; exact mul_mem (mul_mem x0_mem_SV x1_mem_SV) (inv_mem x0_mem_SV)
    · rw [iota1_tau]; exact pi1_mem_SV
    · rw [iota1_pi1]; exact mul_mem (mul_mem x0_mem_SV pi1_mem_SV) (inv_mem x0_mem_SV)
    · rw [iota1_t1]; exact s1_mem_SV
    · rw [iota1_s1]; exact mul_mem (mul_mem x0_mem_SV s1_mem_SV) (inv_mem x0_mem_SV)
  exact hle hg
/-! ### Part 6: Explicit Conjugate Factorizations (Upstream `ThompsonVGen.lean`)

These factorizations support `normalClosure_c3_eq_top`.
-/
/-- The explicit prefix table for `tauConjugatorZero`. -/
def tauConjugatorZeroTable : List (List Bool × List Bool) :=
  [([false, false, false, false], [false]),
   ([false, false, false, true, false], [true, false]),
   ([false, false, false, true, true], [true, true, false, false]),
   ([false, false, true], [true, true, false, true]),
   ([false, true], [true, true, true, false]),
   ([true], [true, true, true, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def tauConjugatorZero : ↥V := mkTableV5 tauConjugatorZeroTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `tauConjugatorOne`. -/
def tauConjugatorOneTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [false, true]),
   ([false, false, false, false, true], [true, false]),
   ([false, false, false, true, false], [true, true]),
   ([false, false, false, true, true], [false, false, false, false]),
   ([false, false, true], [false, false, false, true]),
   ([false, true], [false, false, true, false]),
   ([true], [false, false, true, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def tauConjugatorOne : ↥V := mkTableV5 tauConjugatorOneTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `piOneConjugatorZero`. -/
def piOneConjugatorZeroTable : List (List Bool × List Bool) :=
  [([false, false, false, false], [true, false]),
   ([false, false, false, true, false], [true, true, false]),
   ([false, false, false, true, true], [false, false]),
   ([false, false, true], [false, true]),
   ([false, true], [true, true, true, false]),
   ([true], [true, true, true, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def piOneConjugatorZero : ↥V :=
  mkTableV5 piOneConjugatorZeroTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `piOneConjugatorOne`. -/
def piOneConjugatorOneTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [true, false, true]),
   ([false, false, false, false, true], [true, true, false]),
   ([false, false, false, true, false], [true, true, true]),
   ([false, false, false, true, true], [false, false]),
   ([false, false, true], [false, true]),
   ([false, true], [true, false, false, false]),
   ([true], [true, false, false, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def piOneConjugatorOne : ↥V := mkTableV5 piOneConjugatorOneTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `tOneConjugatorZero`. -/
def tOneConjugatorZeroTable : List (List Bool × List Bool) :=
  [([false, false, false, false], [false]),
   ([false, false, false, true, false], [true, false, false]),
   ([false, false, false, true, true], [true, false, true, false]),
   ([false, false, true], [true, false, true, true]),
   ([false, true], [true, true, false]),
   ([true], [true, true, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def tOneConjugatorZero : ↥V := mkTableV5 tOneConjugatorZeroTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `tOneConjugatorOne`. -/
def tOneConjugatorOneTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [false, true]),
   ([false, false, false, false, true], [true, false, false]),
   ([false, false, false, true, false], [true, false, true]),
   ([false, false, false, true, true], [false, false, false]),
   ([false, false, true], [false, false, true]),
   ([false, true], [true, true, false]),
   ([true], [true, true, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def tOneConjugatorOne : ↥V := mkTableV5 tOneConjugatorOneTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `sOneConjugatorZero`. -/
def sOneConjugatorZeroTable : List (List Bool × List Bool) :=
  [([false, false, false, false], [true, false]),
   ([false, false, false, true], [true, true, false]),
   ([false, false, true], [true, true, true]),
   ([false, true], [false, false]),
   ([true], [false, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def sOneConjugatorZero : ↥V :=
  mkTableV 4 sOneConjugatorZeroTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `sOneConjugatorOne`. -/
def sOneConjugatorOneTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [true, false, true]),
   ([false, false, false, false, true], [true, true, false, false]),
   ([false, false, false, true, false], [true, true, false, true]),
   ([false, false, false, true, true], [true, false, false]),
   ([false, false, true], [true, true, true]),
   ([false, true], [false, false]),
   ([true], [false, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def sOneConjugatorOne : ↥V := mkTableV5 sOneConjugatorOneTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `xOneConjugatorZero`. -/
def xOneConjugatorZeroTable : List (List Bool × List Bool) :=
  [([false, false, false, false], [true, true, false]),
   ([false, false, false, true, false], [true, true, true, false]),
   ([false, false, false, true, true], [true, false]),
   ([false, false, true], [true, true, true, true]),
   ([false, true], [false, false]),
   ([true], [false, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def xOneConjugatorZero : ↥V := mkTableV5 xOneConjugatorZeroTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `xOneConjugatorOne`. -/
def xOneConjugatorOneTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [true, true, false, true]),
   ([false, false, false, false, true], [true, true, true, false]),
   ([false, false, false, true, false], [true, true, true, true]),
   ([false, false, false, true, true], [true, false]),
   ([false, false, true], [true, true, false, false]),
   ([false, true], [false, false]),
   ([true], [false, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def xOneConjugatorOne : ↥V := mkTableV5 xOneConjugatorOneTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `xOneConjugatorTwo`. -/
def xOneConjugatorTwoTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [false, false]),
   ([false, false, false, false, true], [true, true]),
   ([false, false, false, true, false], [true, false]),
   ([false, false, false, true, true], [false, true, false, false]),
   ([false, false, true], [false, true, false, true]),
   ([false, true], [false, true, true, false]),
   ([true], [false, true, true, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def xOneConjugatorTwo : ↥V := mkTableV5 xOneConjugatorTwoTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `xOneConjugatorThree`. -/
def xOneConjugatorThreeTable : List (List Bool × List Bool) :=
  [([false, false, false, false, false], [true, false, false]),
   ([false, false, false, false, true], [true, true]),
   ([false, false, false, true, false], [false, false]),
   ([false, false, false, true, true], [false, true, false]),
   ([false, false, true], [false, true, true]),
   ([false, true], [true, false, true, false]),
   ([true], [true, false, true, true])]
/-- A conjugating permutation in the finite-generator factorization. -/
def xOneConjugatorThree : ↥V :=
  mkTableV5 xOneConjugatorThreeTable (by decide) (by decide) (by decide)
/-- The explicit prefix table for `rootSwapConjugator`. -/
def rootSwapConjugatorTable : List (List Bool × List Bool) :=
  [([false], [true, true]), ([true, false], [false]), ([true, true], [true, false])]
/-- A conjugating permutation in the finite-generator factorization. -/
def rootSwapConjugator : ↥V :=
  mkTableV 2 rootSwapConjugatorTable (by decide) (by decide) (by decide)
lemma conj_c3_mem (g : ↥V) : g * c₃ * g⁻¹ ∈ Subgroup.normalClosure ({c₃} : Set ↥V) := by
  have hc3 : c₃ ∈ Subgroup.normalClosure ({c₃} : Set ↥V) :=
    Subgroup.subset_normalClosure (Set.mem_singleton c₃)
  exact Subgroup.normalClosure_normal.conj_mem c₃ hc3 g
lemma tau_eq_conj_c3 :
    (tauConjugatorZero * cycleFromTable * tauConjugatorZero⁻¹) *
      (tauConjugatorOne * cycleFromTable * tauConjugatorOne⁻¹) = τ := by
  apply Subtype.ext; apply Equiv.ext
  exact congrFun (evalChainFun_eq_of_check 4
    [tauConjugatorZeroTable, threeCycleTable, swapTable tauConjugatorZeroTable,
     tauConjugatorOneTable, threeCycleTable, swapTable tauConjugatorOneTable]
    [tauTable] (by decide))
lemma pi1_eq_conj_c3 :
    (piOneConjugatorZero * cycleFromTable * piOneConjugatorZero⁻¹) *
      (piOneConjugatorOne * cycleFromTable * piOneConjugatorOne⁻¹) = π₁ := by
  apply Subtype.ext; apply Equiv.ext
  exact congrFun (evalChainFun_eq_of_check 4
    [piOneConjugatorZeroTable, threeCycleTable, swapTable piOneConjugatorZeroTable,
     piOneConjugatorOneTable, threeCycleTable, swapTable piOneConjugatorOneTable]
    [piOneTable] (by decide))
lemma t1_eq_conj_c3 :
    (tOneConjugatorZero * cycleFromTable * tOneConjugatorZero⁻¹) *
      (tOneConjugatorOne * cycleFromTable * tOneConjugatorOne⁻¹) = t₁ := by
  apply Subtype.ext; apply Equiv.ext
  exact congrFun (evalChainFun_eq_of_check 3
    [tOneConjugatorZeroTable, threeCycleTable, swapTable tOneConjugatorZeroTable,
     tOneConjugatorOneTable, threeCycleTable, swapTable tOneConjugatorOneTable]
    [tOneTable] (by decide))
lemma s1_eq_conj_c3 :
    (sOneConjugatorZero * cycleFromTable * sOneConjugatorZero⁻¹) *
      (sOneConjugatorOne * cycleFromTable * sOneConjugatorOne⁻¹) = s₁ := by
  apply Subtype.ext; apply Equiv.ext
  exact congrFun (evalChainFun_eq_of_check 4
    [sOneConjugatorZeroTable, threeCycleTable, swapTable sOneConjugatorZeroTable,
     sOneConjugatorOneTable, threeCycleTable, swapTable sOneConjugatorOneTable]
    [sOneTable] (by decide))
lemma x1_eq_conj_c3 :
    (xOneConjugatorZero * cycleFromTable * xOneConjugatorZero⁻¹) *
      (xOneConjugatorOne * cycleFromTable * xOneConjugatorOne⁻¹) *
    (xOneConjugatorTwo * cycleFromTable * xOneConjugatorTwo⁻¹) *
      (xOneConjugatorThree * cycleFromTable * xOneConjugatorThree⁻¹) = x₁ := by
  apply Subtype.ext; apply Equiv.ext
  exact congrFun (evalChainFun_eq_of_check 4
    [xOneConjugatorZeroTable, threeCycleTable, swapTable xOneConjugatorZeroTable,
     xOneConjugatorOneTable, threeCycleTable, swapTable xOneConjugatorOneTable,
     xOneConjugatorTwoTable, threeCycleTable, swapTable xOneConjugatorTwoTable,
     xOneConjugatorThreeTable, threeCycleTable, swapTable xOneConjugatorThreeTable]
    [xOneTable] (by decide))
lemma x0_eq_conj_x1 : (rootSwapConjugator * x₁ * rootSwapConjugator⁻¹) * (α₀ * x₁ * α₀⁻¹) = x₀ := by
  apply Subtype.ext; apply Equiv.ext
  exact congrFun (evalChainFun_eq_of_check 3
    [rootSwapConjugatorTable, xOneTable, swapTable rootSwapConjugatorTable, alphaZeroTable,
     xOneTable, swapTable alphaZeroTable]
    [xZeroTable] (by decide))
end MinimalSubshift
