/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import LeanPool.DolevYao1983.Theorem1

/-!
# Theorem 6: the impatient saboteur

Security against a saboteur that starts conversations but does not wait to be spoken to.

* The impatient saboteur of `T` is the saboteur of `T.mute`, which is `T` with every `αᵢ` empty
  (`impatientAdmissible_eq`), so Lemma 1 and the attacks of Theorem 1 apply to it as they are.
* `not_mem_of_good_invRev` takes the place of the paper's Lemma 7: if a reduced word and its inverse
  are both `Good` with respect to `A`, the word has no letter of `A`.
-/

@[expose] public section

namespace DolevYao1983

open FreeGroup

variable {U : Type*}

/-! ## A word and its inverse -/

/-- In a reduced word, suppose that between any `(a, b)` and the cuts `(u, b)`, `u ≠ a`, around it
there is an `(a, !b)`, for both values of `b`. Then the word has no letter of `a`: an `(a, b)` with
no such `(a, !b)` on its left has one on its right, which again has none on its left. -/
theorem not_mem_of_both {a : U} {s : List (Op U)} (hs : FreeGroup.IsReduced s)
    (h : ∀ b p q, s = p ++ (a, b) :: q →
      (∃ p₁ p₂, p = p₁ ++ (a, !b) :: p₂ ∧ ∀ c ∈ p₂, c.2 = b → c.1 = a) ∨
        ∃ q₁ q₂, q = q₁ ++ (a, !b) :: q₂ ∧ ∀ c ∈ q₁, c.2 = b → c.1 = a) :
    ∀ c ∈ s, c.1 ≠ a := by
  have key : ∀ n b p q, q.length = n → s = p ++ (a, b) :: q →
      ∃ p₁ p₂, p = p₁ ++ (a, !b) :: p₂ ∧ ∀ c ∈ p₂, c.2 = b → c.1 = a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b p q hn e
      refine (h b p q e).resolve_right ?_
      rintro ⟨q₁, q₂, rfl, hq₁⟩
      -- the first `(a, !b)` after this `(a, b)`
      obtain ⟨r₁, r₂, er, hr₁, hno⟩ : ∃ r₁ r₂, q₁ ++ (a, !b) :: q₂ = r₁ ++ (a, !b) :: r₂ ∧
          (∀ c ∈ r₁, c.2 = b → c.1 = a) ∧ (a, !b) ∉ r₁ := by
        by_cases hm : (a, !b) ∈ q₁
        · obtain ⟨r₁, r₂, rfl, hno⟩ := List.eq_append_cons_of_mem hm
          exact ⟨r₁, r₂ ++ (a, !b) :: q₂, by simp, fun c hc => hq₁ c (by simp [hc]), hno⟩
        · exact ⟨q₁, q₂, rfl, hq₁, hm⟩
      rw [er] at e hn
      -- the letter before it is a cut `(u, !b)`
      obtain ⟨t, l, htl⟩ : ∃ t l, (a, b) :: r₁ = t ++ [l] :=
        ⟨_, _, (List.dropLast_append_getLast (by simp)).symm⟩
      have hl : l ∈ (a, b) :: r₁ := by simp [htl]
      have e' : s = (p ++ t) ++ [l, (a, !b)] ++ r₂ := by
        rw [e, ← List.cons_append, htl]; simp
      have hred : l.1 = a → l.2 = !b :=
        (isReduced_cons_cons.1 (hs.infix ⟨p ++ t, r₂, e'.symm⟩)).1
      have hla : l.1 ≠ a := by
        intro hla
        have hl' : l = (a, !b) := Prod.ext hla (hred hla)
        rcases List.mem_cons.1 hl with h1 | h1
        · simp [hl'] at h1
        · exact hno (hl' ▸ h1)
      have hlb : l.2 = !b := by
        rcases List.mem_cons.1 hl with h1 | h1
        · exact absurd (congrArg Prod.fst h1) hla
        · by_contra hne
          exact hla (hr₁ l h1 (by simpa using hne))
      -- so that `(a, !b)` has no `(a, b)` on its left
      obtain ⟨p₁, p₂, ep, hp₂⟩ := ih r₂.length (by rw [← hn]; simp; omega) (!b) (p ++ t ++ [l]) r₂
        rfl (by rw [e']; simp)
      rcases List.eq_nil_or_concat p₂ with rfl | ⟨w, l', rfl⟩
      · have := (List.append_inj' ep rfl).2
        simp only [List.cons.injEq, and_true] at this
        exact hla (congrArg Prod.fst this)
      · have ep' : p ++ t ++ [l] = (p₁ ++ (a, !!b) :: w) ++ [l'] := by rw [ep]; simp
        have := (List.append_inj' ep' rfl).2
        simp only [List.cons.injEq, and_true] at this
        exact hla (hp₂ l (by simp [this]) hlb)
  intro c hc hca
  -- the first letter of `a` has no letter of `a` on its left
  obtain ⟨as, bs, e, hno⟩ := List.eq_append_cons_of_mem (hca ▸ List.mem_map_of_mem hc :
    a ∈ s.map Prod.fst)
  obtain ⟨p, q', rfl, rfl, hq⟩ := List.map_eq_append_iff.1 e
  obtain ⟨⟨u, b⟩, q, rfl, hu, -⟩ := List.map_eq_cons_iff.1 hq
  obtain rfl : u = a := hu
  obtain ⟨p₁, p₂, rfl, -⟩ := key _ b p q rfl rfl
  exact hno (by simp)

/-- If a reduced word and its inverse are both `Good` with respect to `A`, the word has no letter of
`A`. -/
theorem not_mem_of_good_invRev {a : U} {s : List (Op U)} (hs : FreeGroup.IsReduced s)
    (h : Good a s) (h' : Good a (invRev s)) : ∀ c ∈ s, c.1 ≠ a := by
  refine not_mem_of_both hs fun b p q e => ?_
  cases b with
  | false => exact h p q e
  | true =>
    have flip : ∀ {l : List (Op U)}, SepFree a l → ∀ c ∈ invRev l, c.2 = true → c.1 = a :=
      fun hl c hc hc2 => hl (c.1, !c.2) (mem_invRev.1 hc) (by simp [hc2])
    have cut : ∀ {l l₁ l₂ : List (Op U)}, invRev l = l₁ ++ E a :: l₂ →
        l = invRev l₂ ++ (a, false) :: invRev l₁ := fun {l l₁ l₂} e => by
      rw [← invRev_invRev (L₁ := l), e]; simp [invRev, E]
    rcases h' (invRev q) (invRev p) (by rw [e]; simp [invRev, D]) with
      ⟨l₁, l₂, e, hl⟩ | ⟨l₁, l₂, e, hl⟩
    · exact Or.inr ⟨_, _, cut e, flip hl⟩
    · exact Or.inl ⟨_, _, cut e, fun c hc hc2 => flip (l := l₁) hl c hc hc2⟩

namespace Protocol

/-! ## The impatient saboteur as a saboteur -/

/-- `T` with every `αᵢ` replaced by the empty word. -/
def mute (T : Protocol) : Protocol where
  α := T.α.map fun _ => []
  β := T.β
  α_pos := by simpa using T.α_pos
  β_length := by simpa using T.β_length
  α_mem := by simp
  β_mem := T.β_mem
  α_reduced := by simp
  β_reduced := T.β_reduced

/-- The impatient saboteur of `T` can apply the words that the saboteur of `T.mute` can apply. -/
theorem impatientAdmissible_eq (T : Protocol) (z : U) :
    T.impatientAdmissible z = T.mute.admissible z := by
  ext s
  rw [impatientAdmissible, admissible, Language.mem_kstar_iff_exists_nonempty,
    Language.mem_kstar_iff_exists_nonempty]
  refine exists_congr fun L => and_congr_right fun _ => forall₂_congr fun w _ =>
    and_congr_left fun hw => ?_
  simp only [Language.mem_add]
  refine ⟨fun h => h.imp_left Or.inl, ?_⟩
  rintro ((h | ⟨i, hi, -, a, b, -, rfl⟩) | h)
  · exact Or.inl h
  · simp [mute, word] at hw
  · exact Or.inr h

theorem mute_symBalanced_iff {T : Protocol} {x y : U} (hxy : x ≠ y) :
    T.mute.SymBalanced ↔ T.RepliesBalanced x y := by
  simp [mute, SymBalanced, RepliesBalanced, Balancing, D_mem_word, E_mem_word, hxy]

/-- A saboteur that does not wait is no stronger: security implies security against an impatient
saboteur. -/
theorem Secure.impatientSecure {T : Protocol} {x y z : U} (h : T.Secure x y z) :
    T.ImpatientSecure x y z := by
  rintro ⟨γ, hγ, hN⟩
  obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.1 hγ
  exact h ⟨_, mem_admissible.2 ⟨L, rfl, fun g hg => (hL g hg).imp_left Or.inl⟩, hN⟩

/-! ## Messages -/

/-- `Nₘ₊₁(X, Y)` is a product of words `αᵢ(X, Y)` and `βᵢ(X, Y)`. -/
theorem exists_N_eq_flatten (T : Protocol) (x y : U) (m : ℕ) (hm : m < T.size) :
    ∃ L : List (List (Op U)), T.N x y m hm = L.flatten ∧
      ∀ w ∈ L, (∃ s ∈ T.α, w = word s x y) ∨
        ∃ (i : ℕ) (hi : i < T.β.length), w = word T.β[i] x y := by
  have hstep : ∀ (m : ℕ) (hm : m < T.size), (∃ s ∈ T.α, word (T.step m hm) x y = word s x y) ∨
      ∃ (i : ℕ) (hi : i < T.β.length), word (T.step m hm) x y = word T.β[i] x y := by
    intro m hm
    rcases T.step_cases m hm with ⟨i, hi, -, e⟩ | ⟨i, hi, -, e⟩
    · exact Or.inl ⟨_, List.getElem_mem hi, by rw [e]⟩
    · exact Or.inr ⟨i, hi, by rw [e]⟩
  induction m with
  | zero => exact ⟨[word (T.step 0 hm) x y], by simp [N], by simpa using hstep 0 hm⟩
  | succ m ih =>
    obtain ⟨L, e, hL⟩ := ih (by omega)
    refine ⟨word (T.step (m + 1) hm) x y :: L, by simp [N, e], fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    exacts [hstep (m + 1) hm, hL w hw]

/-- The messages between `X` and `Y` hold only operators of `X` and `Y`. -/
theorem mem_N {T : Protocol} {x y : U} {m : ℕ} {hm : m < T.size} {o : Op U}
    (h : o ∈ T.N x y m hm) : o.1 = x ∨ o.1 = y := by
  obtain ⟨L, e, hL⟩ := T.exists_N_eq_flatten x y m hm
  rw [e, List.mem_flatten] at h
  obtain ⟨w, hw, ho⟩ := h
  have : ∃ s, w = word s x y := by
    rcases hL w hw with ⟨s, -, e⟩ | ⟨i, hi, e⟩
    exacts [⟨s, e⟩, ⟨_, e⟩]
  obtain ⟨s, rfl⟩ := this
  rcases mem_word_cases ho with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [E, D]

/-- If the replies are balanced, every reduced message is `Good` with respect to `Y`. -/
theorem good_N [DecidableEq U] {T : Protocol} {x y : U} (hxy : x ≠ y)
    (hb : T.mute.SymBalanced) (m : ℕ) (hm : m < T.size) : Good y (reduce (T.N x y m hm)) := by
  obtain ⟨L, e, hL⟩ := T.exists_N_eq_flatten x y m hm
  rw [e]
  refine good_flatten fun w hw => ?_
  rcases hL w hw with ⟨s, hs, rfl⟩ | ⟨i, hi, rfl⟩
  · refine ⟨isReduced_word (T.α_reduced s hs) hxy, Or.inl fun hd => ?_⟩
    rcases D_mem_word.1 hd with ⟨-, h⟩ | ⟨h, -⟩
    exacts [hxy h, T.α_mem s hs h]
  · exact gen_props (z := x) hb hxy.symm (Or.inr ⟨i, hi, x, y, hxy, rfl⟩)

theorem not_impatientSecure_of_obt {T : Protocol} {x y z : U} {m : ℕ} {hm : m < T.size}
    (h : T.mute.Obtainable z (FreeGroup.mk (T.N x y m hm))⁻¹) : ¬ T.ImpatientSecure x y z := by
  obtain ⟨γ, hγ, e⟩ := h
  refine not_not.2 ⟨γ, T.impatientAdmissible_eq z ▸ hγ, m, hm, red_nil_iff.2 ?_⟩
  rw [← mul_mk, e, inv_mul_cancel]

end Protocol

open Protocol

/-- **Theorem 6 of Dolev and Yao (1983).** Let `X`, `Y`, `Z` be distinct users. A two-party cascade
protocol `T` is secure against an impatient saboteur iff the reduced form of every message
`Nₖ(X, Y)` contains `E_X` or `E_Y`, and every `βₖ(X, Y)` has the balancing property with respect to
`Y`. -/
theorem theorem6 [DecidableEq U] (T : Protocol) (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x)
    (hzy : z ≠ y) :
    T.ImpatientSecure x y z ↔ T.MessagesEncrypted x y ∧ T.RepliesBalanced x y := by
  constructor
  · intro hs
    refine ⟨fun m hm => ?_, ?_⟩
    · -- without `E_X` and `E_Y`, the reduced message has only decryptions
      by_contra hic
      rw [not_or] at hic
      refine not_impatientSecure_of_obt (m := m) (hm := hm) ?_ hs
      rw [← reduce.self (L := T.N x y m hm)]
      refine obt_inv fun p hp => obt_inv_letter _ (Or.inr ?_)
      obtain ⟨u, b⟩ := p
      cases b with
      | false => rfl
      | true =>
        rcases mem_N (reduce.red.sublist.subset hp) with h | h
        · obtain rfl : u = x := h
          exact absurd hp hic.1
        · obtain rfl : u = y := h
          exact absurd hp hic.2
    · -- an unbalanced reply gives `D_X` and `D_Y`
      by_contra hb
      rw [← mute_symBalanced_iff hxy] at hb
      refine not_impatientSecure_of_obt (m := 0) (hm := T.size_pos) (obt_inv fun p hp => ?_) hs
      obtain ⟨u, b⟩ := p
      cases b with
      | false => exact obt_inv_letter _ (Or.inr rfl)
      | true =>
        have huz : u ≠ z := by
          rcases mem_N hp with h | h
          · exact fun e => hzx (e.symm.trans h)
          · exact fun e => hzy (e.symm.trans h)
        exact inv_mk_E u ▸ obt_D_of_not_balanced hb huz
  · rintro ⟨hic, hb⟩ ⟨γ, hγ, m, hm, hr⟩
    rw [← mute_symBalanced_iff hxy] at hb
    rw [impatientAdmissible_eq] at hγ
    -- the reduced form of `γ` is the inverse of the reduced message
    have e : reduce γ = invRev (reduce (T.N x y m hm)) := by
      rw [red_nil_iff, ← mul_mk, mul_eq_one_iff_eq_inv] at hr
      rw [← toWord_mk, hr, toWord_inv, toWord_mk]
    have hred : FreeGroup.IsReduced (reduce (T.N x y m hm)) :=
      toWord_mk (L₁ := T.N x y m hm) ▸ isReduced_toWord
    -- so the reduced message has no letter of `Y`
    have hy := not_mem_of_good_invRev hred (good_N hxy hb m hm) (e ▸ good_reduce hb hzy.symm hγ)
    have hx : E x ∈ reduce (T.N x y m hm) := (hic m hm).resolve_right fun h => hy _ h rfl
    -- and holds both `E_X` and `D_X`
    have hbal := (good_reduce hb hzx.symm hγ).balancing
    rw [e, Balancing, D_mem_invRev, E_mem_invRev] at hbal
    exact not_mem_both hred
      (fun p hp => (mem_N (reduce.red.sublist.subset hp)).resolve_right (hy p hp)) (hbal hx) hx

end DolevYao1983
