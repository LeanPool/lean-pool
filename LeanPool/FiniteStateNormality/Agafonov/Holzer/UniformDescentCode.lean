/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformDescentDefs

/-!
# Numerical code of the descent

Holzer (2002), Theorem 8. The descent state is mirrored by a state whose seven
components are natural numbers: the permutation is replaced by its code and the
Boolean flags by zero and one. The step and the output descriptor of the coded
state are given by arithmetic on the components and by three tables on
permutation codes.
-/

@[expose] public section



namespace Agafonov.Holzer

noncomputable section

attribute [local irreducible] uniformPermCode

open Classical in
/-- Apply a permutation transformation to the permutation coded by `c`;
codes that do not belong to a permutation go to zero. -/
def uniformCodeMap (f : BarringtonPerm → BarringtonPerm) (c : ℕ) : ℕ :=
  if h : ∃ a, uniformPermCode a = c then uniformPermCode (f h.choose) else 0

theorem uniformCodeMap_code (f : BarringtonPerm → BarringtonPerm) (a : BarringtonPerm) :
    uniformCodeMap f (uniformPermCode a) = uniformPermCode (f a) := by
  have h : ∃ b, uniformPermCode b = uniformPermCode a := ⟨a, rfl⟩
  unfold uniformCodeMap
  rw [dite_eq_left h]
  congr 1
  rw [uniformPermCode_injective h.choose_spec]

/-- The code of the target of the permutation coded by `c`, twisted by the flag
`s` and replaced by the identity unless the flag `u` is one. -/
def permCodeQ (s u c : ℕ) : ℕ :=
  uniformCodeMap (fun a => descTwist (decide (s = 1))
    (if u = 1 then barringtonTarget a else 1)) c

/-- A coded descent state. -/
structure DCode where
  /-- Heap address of the current formula node. -/
  p : ℕ
  /-- Numeric code for the accumulated target conjugator. -/
  ac : ℕ
  /-- Encoded polarity of the current node. -/
  e : ℕ
  /-- Residual instruction index within the current subword. -/
  j : ℕ
  /-- Power of eight tracking the remaining descent fuel. -/
  big : ℕ
  /-- Numeric inversion flag of the current subword. -/
  s : ℕ
  /-- Numeric flag for ending at an explicit target constant. -/
  k : ℕ

/-- The code of a descent state. -/
def descCode (σ : DescState) : DCode :=
  ⟨σ.p, uniformPermCode σ.a, σ.e.toNat, σ.j, σ.big, σ.s.toNat, σ.kst.toNat⟩

/-- Coded version of `descMove`; the flip argument is a number, one for flip. -/
def dcMove (c : DCode) (p ac e j f : ℕ) : DCode :=
  ⟨p, ac, e, j, c.big / 8, if f = 1 then 1 - c.s else c.s, c.k⟩

/-- Coded version of `descAnd`; `f` is the flip flag of the effective form. -/
def dcAnd (c : DCode) (L b r e : ℕ) : DCode :=
  if b = 0 then dcMove c (2 * c.p) (uniformCodeMap (· * uniformBarringtonConjugatorS) c.ac) e r 0
  else if b = 1 then
    dcMove c (2 * c.p + 1) (uniformCodeMap (· * uniformBarringtonConjugatorT) c.ac) e r 0
  else if b = 2 then
    dcMove c (2 * c.p) (uniformCodeMap (· * uniformBarringtonConjugatorS) c.ac) e (L - 1 - r) 1
  else if b = 3 then
    dcMove c (2 * c.p + 1) (uniformCodeMap (· * uniformBarringtonConjugatorT) c.ac) e
      (L - 1 - r) 1
  else { c with p := 0, big := c.big / 8 }

/-- Coded version of `descOr`. -/
def dcOr (c : DCode) (L b r e : ℕ) : DCode :=
  if b = 0 then
    (if r = 0 then { c with k := 1, big := c.big / 8 } else { c with p := 0, big := c.big / 8 })
  else if b = 1 then
    dcMove c (2 * c.p + 1) (uniformCodeMap (· * uniformBarringtonConjugatorT) c.ac) e r 0
  else if b = 2 then
    dcMove c (2 * c.p) (uniformCodeMap (· * uniformBarringtonConjugatorS) c.ac) e r 0
  else if b = 3 then
    dcMove c (2 * c.p + 1) (uniformCodeMap (· * uniformBarringtonConjugatorT) c.ac) e
      (L - 1 - r) 1
  else if b = 4 then
    dcMove c (2 * c.p) (uniformCodeMap (· * uniformBarringtonConjugatorS) c.ac) e (L - 1 - r) 1
  else { c with p := 0, big := c.big / 8 }

/-- Coded version of `descStep`. The flip flags are given to `dcAnd`/`dcOr`
through the move; the polarity argument is the child polarity. -/
def dcStep (lab : ℕ → ℕ) (c : DCode) : DCode :=
  if c.k = 1 ∨ c.big < 8 then { c with big := c.big / 8 } else
  let L := c.big / 8
  let b := c.j / L
  let r := c.j % L
  if lab c.p = 3 then
    (if b = 0 then dcMove c (2 * c.p) c.ac (1 - c.e) r 0
     else { c with p := 0, big := c.big / 8 })
  else if lab c.p = 4 then
    (if c.e = 1 then dcOr c L b r 0 else dcAnd c L b r 0)
  else if lab c.p = 5 then
    (if c.e = 1 then dcAnd c L b r 1 else dcOr c L b r 1)
  else { c with big := c.big / 8 }

/-- Coded version of `descOut`. -/
def dcOut (lab : ℕ → ℕ) (c : DCode) : CWStreamDescriptor :=
  if c.k = 1 then (0, 0, permCodeQ c.s 1 c.ac, permCodeQ c.s 1 c.ac)
  else if c.j ≠ 0 then (0, 0, uniformPermCode 1, uniformPermCode 1)
  else if lab c.p = 1 ∨ lab c.p = 2 then
    (0, 0, permCodeQ c.s (if lab c.p = 2 then 1 - c.e else c.e) c.ac,
      permCodeQ c.s (if lab c.p = 2 then 1 - c.e else c.e) c.ac)
  else if 6 ≤ lab c.p then
    (1, lab c.p - 6, permCodeQ c.s c.e c.ac, permCodeQ c.s (1 - c.e) c.ac)
  else (0, 0, uniformPermCode 1, uniformPermCode 1)

/-- The coded state after `h` steps. -/
def dcRun (lab : ℕ → ℕ) : ℕ → DCode → DCode
  | 0, c => c
  | h + 1, c => dcRun lab h (dcStep lab c)

theorem dcMove_code (σ : DescState) (p : ℕ) (a : BarringtonPerm) (e : Bool) (j : ℕ)
    (f : Bool) :
    dcMove (descCode σ) p (uniformPermCode a) e.toNat j f.toNat =
      descCode (descMove σ p a e j f) := by
  obtain ⟨p', a', e', j', b', s', k'⟩ := σ
  cases f <;> cases s' <;> simp [dcMove, descCode, descMove]

theorem dcMove_codeMap (σ : DescState) (p : ℕ) (g : BarringtonPerm → BarringtonPerm)
    (e : Bool) (j : ℕ) (f : Bool) :
    dcMove (descCode σ) p (uniformCodeMap g (descCode σ).ac) e.toNat j f.toNat =
      descCode (descMove σ p (g σ.a) e j f) := by
  have h : (descCode σ).ac = uniformPermCode σ.a := rfl
  rw [h, uniformCodeMap_code]
  exact dcMove_code σ p (g σ.a) e j f

theorem dcAnd_code (σ : DescState) (L b r : ℕ) (e : Bool) :
    dcAnd (descCode σ) L b r e.toNat = descCode (descAnd σ L b r e) := by
  rcases b with _ | _ | _ | _ | b
  · exact dcMove_codeMap σ (2 * σ.p) (· * uniformBarringtonConjugatorS) e r false
  · exact dcMove_codeMap σ (2 * σ.p + 1) (· * uniformBarringtonConjugatorT) e r false
  · exact dcMove_codeMap σ (2 * σ.p) (· * uniformBarringtonConjugatorS) e (L - 1 - r) true
  · exact dcMove_codeMap σ (2 * σ.p + 1) (· * uniformBarringtonConjugatorT) e (L - 1 - r) true
  · simp [dcAnd, descAnd, descCode]

theorem dcOr_code (σ : DescState) (L b r : ℕ) (e : Bool) :
    dcOr (descCode σ) L b r e.toNat = descCode (descOr σ L b r e) := by
  rcases b with _ | _ | _ | _ | _ | b
  · by_cases hr : r = 0 <;> simp [dcOr, descOr, descCode, hr]
  · exact dcMove_codeMap σ (2 * σ.p + 1) (· * uniformBarringtonConjugatorT) e r false
  · exact dcMove_codeMap σ (2 * σ.p) (· * uniformBarringtonConjugatorS) e r false
  · exact dcMove_codeMap σ (2 * σ.p + 1) (· * uniformBarringtonConjugatorT) e (L - 1 - r) true
  · exact dcMove_codeMap σ (2 * σ.p) (· * uniformBarringtonConjugatorS) e (L - 1 - r) true
  · simp [dcOr, descOr, descCode]

theorem dcStep_code (lab : ℕ → ℕ) (σ : DescState) :
    dcStep lab (descCode σ) = descCode (descStep lab σ) := by
  by_cases hk : σ.kst ∨ σ.big < 8
  · have hk' : (descCode σ).k = 1 ∨ (descCode σ).big < 8 := by
      rcases hk with hk | hk
      · left
        simp [descCode, hk]
      · right
        exact hk
    simp only [dcStep, descStep, ite_eq_left hk, ite_eq_left hk']
    rfl
  · have hk' : ¬ ((descCode σ).k = 1 ∨ (descCode σ).big < 8) := by
      intro h
      apply hk
      rcases h with h | h
      · left
        simpa [descCode] using h
      · right
        exact h
    simp only [dcStep, descStep, ite_eq_right hk, ite_eq_right hk']
    have hl : (descCode σ).p = σ.p := rfl
    have hb : (descCode σ).big = σ.big := rfl
    have hj : (descCode σ).j = σ.j := rfl
    rw [hl, hb, hj]
    by_cases h3 : lab σ.p = 3
    · rw [ite_eq_left h3]
      simp only [h3]
      by_cases h0 : σ.j / (σ.big / 8) = 0
      · simp only [ite_eq_left h0]
        have he : 1 - (descCode σ).e = (!σ.e).toNat := by
          cases hh : σ.e <;> simp [descCode, hh]
        have h := dcMove_code σ (2 * σ.p) σ.a (!σ.e) (σ.j % (σ.big / 8)) false
        rw [← he] at h
        exact h
      · simp only [ite_eq_right h0]
        simp [descCode]
    · rw [ite_eq_right h3]
      by_cases h4 : lab σ.p = 4
      · rw [ite_eq_left h4]
        simp only [h4]
        cases he : σ.e
        · simpa [he, descCode] using dcAnd_code σ (σ.big / 8) (σ.j / (σ.big / 8))
            (σ.j % (σ.big / 8)) false
        · simpa [he, descCode] using dcOr_code σ (σ.big / 8) (σ.j / (σ.big / 8))
            (σ.j % (σ.big / 8)) false
      · rw [ite_eq_right h4]
        by_cases h5 : lab σ.p = 5
        · rw [ite_eq_left h5]
          simp only [h5]
          cases he : σ.e
          · simpa [he, descCode] using dcOr_code σ (σ.big / 8) (σ.j / (σ.big / 8))
              (σ.j % (σ.big / 8)) true
          · simpa [he, descCode] using dcAnd_code σ (σ.big / 8) (σ.j / (σ.big / 8))
              (σ.j % (σ.big / 8)) true
        · rw [ite_eq_right h5]
          have h3' : ¬ lab σ.p = 3 := h3
          simp [descCode]

/-- The coded initial state at the root. -/
def dcInit (big j : ℕ) : DCode :=
  ⟨1, uniformPermCode 1, 0, j, big, 0, 0⟩

theorem dcInit_code (big j : ℕ) : descCode (descInit big j) = dcInit big j := rfl

/-- The four components of a descriptor, indexed by numbers. -/
def dcComp (i : ℕ) (d : CWStreamDescriptor) : ℕ :=
  if i = 0 then d.1 else if i = 1 then d.2.1 else if i = 2 then d.2.2.1 else d.2.2.2

theorem dcRun_code (lab : ℕ → ℕ) (h : ℕ) :
    ∀ σ : DescState, dcRun lab h (descCode σ) = descCode (descRun lab h σ) := by
  induction h with
  | zero => intro σ; rfl
  | succ h ih =>
      intro σ
      rw [dcRun, descRun, dcStep_code, ih]

theorem permCodeQ_code (a : BarringtonPerm) (s u : Bool) :
    permCodeQ s.toNat u.toNat (uniformPermCode a) =
      uniformPermCode (descTwist s (if u then barringtonTarget a else 1)) := by
  unfold permCodeQ
  rw [uniformCodeMap_code]
  cases s <;> cases u <;> simp

theorem dcOut_code (lab : ℕ → ℕ) (σ : DescState) :
    dcOut lab (descCode σ) = descOut lab σ := by
  have hq : ∀ s u : Bool, permCodeQ s.toNat u.toNat (uniformPermCode σ.a) =
      uniformPermCode (descTwist s (if u then barringtonTarget σ.a else 1)) :=
    fun s u => permCodeQ_code σ.a s u
  have hs : (descCode σ).s = σ.s.toNat := rfl
  have he : (descCode σ).e = σ.e.toNat := rfl
  have ha : (descCode σ).ac = uniformPermCode σ.a := rfl
  have hp : (descCode σ).p = σ.p := rfl
  have hj : (descCode σ).j = σ.j := rfl
  have hk : (descCode σ).k = σ.kst.toNat := rfl
  unfold dcOut descOut
  rw [hs, he, ha, hp, hj, hk]
  by_cases hkst : σ.kst = true
  · have h1 := hq σ.s true
    simp only [hkst, Bool.toNat_true, ite_true] at h1 ⊢
    rw [h1]
  · have hkf : σ.kst = false := by simpa using hkst
    simp only [hkf, Bool.toNat_false]
    simp only [zero_ne_one, ite_false]
    by_cases hj0 : σ.j = 0
    · simp only [hj0, ne_eq, not_true_eq_false, ite_false]
      by_cases hl : lab σ.p = 1 ∨ lab σ.p = 2
      · simp only [hl, ite_true]
        have h1 := hq σ.s (uniformBarringtonXor (decide (lab σ.p = 2)) σ.e)
        have h2 : (uniformBarringtonXor (decide (lab σ.p = 2)) σ.e).toNat =
            (if lab σ.p = 2 then 1 - σ.e.toNat else σ.e.toNat) := by
          cases σ.e <;> by_cases h : lab σ.p = 2 <;> simp [uniformBarringtonXor, h]
        rw [h2] at h1
        simp only [h1]
        cases hx : uniformBarringtonXor (decide (lab σ.p = 2)) σ.e <;> simp
      · simp only [hl, ite_false]
        by_cases h6 : 6 ≤ lab σ.p
        · simp only [h6, ite_true]
          have h1 := hq σ.s (uniformBarringtonXor false σ.e)
          have h2 := hq σ.s (uniformBarringtonXor true σ.e)
          have h3 : (uniformBarringtonXor false σ.e).toNat = σ.e.toNat := by
            cases σ.e <;> rfl
          have h4 : (uniformBarringtonXor true σ.e).toNat = 1 - σ.e.toNat := by
            cases σ.e <;> rfl
          rw [h3] at h1
          rw [h4] at h2
          simp [h1, h2]
        · simp [h6]
    · simp [hj0]

end

end Agafonov.Holzer
