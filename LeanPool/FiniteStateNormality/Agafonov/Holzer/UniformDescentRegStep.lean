/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformDescentCode
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegIter

/-!
# Register computability of the coded descent step and output

Holzer (2002), Theorem 8. The step and the output descriptor of the coded
descent are built from conditionals on register computable guards, arithmetic
on the seven fields and finite tables on permutation codes. This module shows
that every such construction is register computable, by following the shape of
the definitions of `dcStep` and `dcOut` with a closure lemma for conditionals.
-/

@[expose] public section



namespace Agafonov.Holzer

noncomputable section

attribute [local irreducible] uniformPermCode

variable {r : ℕ}

/-- A guard whose zero-one indicator is register computable. -/
abbrev IndReg (P : (Fin r → ℕ) → Prop) [DecidablePred P] : Prop :=
  RegComp r (fun y => if P y then 1 else 0)

theorem IndReg.eq {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    IndReg (fun y => f y = g y) :=
  RegComp.indEq hf hg

theorem IndReg.lt {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    IndReg (fun y => f y < g y) :=
  RegComp.indLt hf hg

theorem IndReg.not {P : (Fin r → ℕ) → Prop} [DecidablePred P] (h : IndReg P) :
    IndReg (fun y => ¬ P y) :=
  RegComp.of_eq (fun y => by by_cases hy : P y <;> simp [hy])
    (RegComp.sub (RegComp.const r 1) h)

theorem IndReg.or {P Q : (Fin r → ℕ) → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : IndReg P) (hQ : IndReg Q) : IndReg (fun y => P y ∨ Q y) :=
  RegComp.of_eq (fun y => by by_cases a : P y <;> by_cases b : Q y <;> simp [a, b])
    (RegComp.sub (RegComp.const r 1)
      (RegComp.mul (RegComp.sub (RegComp.const r 1) hP)
        (RegComp.sub (RegComp.const r 1) hQ)))

theorem IndReg.le {f g : (Fin r → ℕ) → ℕ} (hf : RegComp r f) (hg : RegComp r g) :
    IndReg (fun y => f y ≤ g y) :=
  RegComp.of_eq (fun y => by
      by_cases h : f y ≤ g y
      · have h' : ¬ g y < f y := Nat.not_lt.mpr h
        simp [h, h']
      · have h' : g y < f y := Nat.lt_of_not_le h
        simp [h, h'])
    (RegComp.sub (RegComp.const r 1) (RegComp.indLt hg hf))

/-- Conditionals on register computable guards are register computable. -/
theorem RegComp.ite {P : (Fin r → ℕ) → Prop} [DecidablePred P]
    {f g : (Fin r → ℕ) → ℕ} (hP : IndReg P) (hf : RegComp r f) (hg : RegComp r g) :
    RegComp r (fun y => if P y then f y else g y) :=
  RegComp.of_eq (fun y => by by_cases hy : P y <;> simp [hy])
    (RegComp.add (RegComp.mul hf hP)
      (RegComp.mul hg (RegComp.sub (RegComp.const r 1) hP)))

/-- A function into a type with numerical projections is register computable
when every projection is. -/
def ProjReg {ι α : Type} (π : ι → α → ℕ) (S : (Fin r → ℕ) → α) : Prop :=
  ∀ i, RegComp r (fun y => π i (S y))

theorem ProjReg.ite {ι α : Type} {π : ι → α → ℕ} {P : (Fin r → ℕ) → Prop}
    [DecidablePred P] {S T : (Fin r → ℕ) → α}
    (hP : IndReg P) (hS : ProjReg π S) (hT : ProjReg π T) :
    ProjReg π (fun y => if P y then S y else T y) := by
  intro i
  exact RegComp.of_eq (fun y => by by_cases hy : P y <;> simp [hy])
    (RegComp.ite hP (hS i) (hT i))

/-- The seven digits of a coded descent state, in field order. -/
def dcDigit (c : DCode) (i : Fin 7) : ℕ :=
  if i.val = 0 then c.p else
  if i.val = 1 then c.ac else
  if i.val = 2 then c.e else
  if i.val = 3 then c.j else
  if i.val = 4 then c.big else
  if i.val = 5 then c.s else c.k

/-- A coded descent state whose seven fields are register computable. -/
abbrev DCReg (S : (Fin r → ℕ) → DCode) : Prop :=
  ProjReg (fun (i : Fin 7) (c : DCode) => dcDigit c i) S

/-- A descriptor whose four components are register computable. -/
abbrev TReg (S : (Fin r → ℕ) → CWStreamDescriptor) : Prop :=
  ProjReg (fun (i : ℕ) (d : CWStreamDescriptor) => dcComp i d) S

theorem DCReg.mk {p ac e j big s k : (Fin r → ℕ) → ℕ}
    (hp : RegComp r p) (hac : RegComp r ac) (he : RegComp r e) (hj : RegComp r j)
    (hbig : RegComp r big) (hs : RegComp r s) (hk : RegComp r k) :
    DCReg (fun y => (⟨p y, ac y, e y, j y, big y, s y, k y⟩ : DCode)) := by
  intro i
  fin_cases i
  · exact RegComp.of_eq (fun _ => rfl) hp
  · exact RegComp.of_eq (fun _ => rfl) hac
  · exact RegComp.of_eq (fun _ => rfl) he
  · exact RegComp.of_eq (fun _ => rfl) hj
  · exact RegComp.of_eq (fun _ => rfl) hbig
  · exact RegComp.of_eq (fun _ => rfl) hs
  · exact RegComp.of_eq (fun _ => rfl) hk

theorem DCReg.p {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    RegComp r (fun y => (c y).p) :=
  RegComp.of_eq (fun _ => rfl) (hc 0)

theorem DCReg.ac {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    RegComp r (fun y => (c y).ac) :=
  RegComp.of_eq (fun _ => rfl) (hc 1)

theorem DCReg.e {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    RegComp r (fun y => (c y).e) :=
  RegComp.of_eq (fun _ => rfl) (hc 2)

theorem DCReg.j {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    RegComp r (fun y => (c y).j) :=
  RegComp.of_eq (fun _ => rfl) (hc 3)

theorem DCReg.big {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    RegComp r (fun y => (c y).big) :=
  RegComp.of_eq (fun _ => rfl) (hc 4)

theorem DCReg.s {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    RegComp r (fun y => (c y).s) :=
  RegComp.of_eq (fun _ => rfl) (hc 5)

theorem DCReg.k {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    RegComp r (fun y => (c y).k) :=
  RegComp.of_eq (fun _ => rfl) (hc 6)

theorem TReg.mk {a b c d : (Fin r → ℕ) → ℕ}
    (ha : RegComp r a) (hb : RegComp r b) (hc : RegComp r c) (hd : RegComp r d) :
    TReg (fun y => ((a y, b y, c y, d y) : CWStreamDescriptor)) := by
  intro i
  by_cases h0 : i = 0
  · exact RegComp.of_eq (fun y => by simp [dcComp, h0]) ha
  by_cases h1 : i = 1
  · exact RegComp.of_eq (fun y => by simp [dcComp, h1]) hb
  by_cases h2 : i = 2
  · exact RegComp.of_eq (fun y => by simp [dcComp, h2]) hc
  · exact RegComp.of_eq (fun y => by simp [dcComp, h0, h1, h2]) hd

/-- Applying a fixed transformation to a permutation code is a finite table
lookup, hence register computable. -/
theorem uniformCodeMap_of_ge (f : BarringtonPerm → BarringtonPerm) {c : ℕ}
    (h : 5 ^ 5 ≤ c) : uniformCodeMap f c = 0 := by
  unfold uniformCodeMap
  rw [dite_eq_right]
  rintro ⟨a, ha⟩
  have h1 : c < 5 ^ 5 := ha ▸ uniformPermCode_lt a
  exact absurd h (Nat.not_le.mpr h1)

theorem regComp_codeMap (f : BarringtonPerm → BarringtonPerm) {c : (Fin r → ℕ) → ℕ}
    (hc : RegComp r c) : RegComp r (fun y => uniformCodeMap f (c y)) :=
  RegComp.of_eq (fun y => by
      by_cases h : c y < 5 ^ 5
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, uniformCodeMap_of_ge f (Nat.le_of_not_lt h)])
    (RegComp.table hc (uniformCodeMap f) (5 ^ 5))

theorem permCodeQ_eq (s u c : ℕ) :
    permCodeQ s u c =
      if s = 1 then
        (if u = 1 then uniformCodeMap (fun a => descTwist true (barringtonTarget a)) c
          else uniformCodeMap (fun _ => descTwist true 1) c)
      else
        (if u = 1 then uniformCodeMap (fun a => descTwist false (barringtonTarget a)) c
          else uniformCodeMap (fun _ => descTwist false 1) c) := by
  unfold permCodeQ
  by_cases hs : s = 1 <;> by_cases hu : u = 1 <;> simp [hs, hu]

theorem regComp_permCodeQ {s u c : (Fin r → ℕ) → ℕ}
    (hs : RegComp r s) (hu : RegComp r u) (hc : RegComp r c) :
    RegComp r (fun y => permCodeQ (s y) (u y) (c y)) := by
  have hs1 : IndReg (fun y => s y = 1) := IndReg.eq hs (RegComp.const r 1)
  have hu1 : IndReg (fun y => u y = 1) := IndReg.eq hu (RegComp.const r 1)
  refine RegComp.of_eq (fun y => (permCodeQ_eq (s y) (u y) (c y)).symm) ?_
  exact RegComp.ite hs1
    (RegComp.ite hu1 (regComp_codeMap _ hc) (regComp_codeMap _ hc))
    (RegComp.ite hu1 (regComp_codeMap _ hc) (regComp_codeMap _ hc))

/-! ### Leaves of the step -/

theorem DCReg.withBig {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    DCReg (fun y => { c y with big := (c y).big / 8 }) :=
  DCReg.mk hc.p hc.ac hc.e hc.j (RegComp.div hc.big (RegComp.const r 8)) hc.s hc.k

theorem DCReg.withPBig {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    DCReg (fun y => { c y with p := 0, big := (c y).big / 8 }) :=
  DCReg.mk (RegComp.const r 0) hc.ac hc.e hc.j (RegComp.div hc.big (RegComp.const r 8))
    hc.s hc.k

theorem DCReg.withKBig {c : (Fin r → ℕ) → DCode} (hc : DCReg c) :
    DCReg (fun y => { c y with k := 1, big := (c y).big / 8 }) :=
  DCReg.mk hc.p hc.ac hc.e hc.j (RegComp.div hc.big (RegComp.const r 8)) hc.s
    (RegComp.const r 1)

theorem DCReg.move {c : (Fin r → ℕ) → DCode} {p ac e j f : (Fin r → ℕ) → ℕ}
    (hc : DCReg c) (hp : RegComp r p) (hac : RegComp r ac) (he : RegComp r e)
    (hj : RegComp r j) (hf : RegComp r f) :
    DCReg (fun y => dcMove (c y) (p y) (ac y) (e y) (j y) (f y)) :=
  DCReg.mk hp hac he hj (RegComp.div hc.big (RegComp.const r 8))
    (RegComp.ite (IndReg.eq hf (RegComp.const r 1))
      (RegComp.sub (RegComp.const r 1) hc.s) hc.s) hc.k

theorem DCReg.and {c : (Fin r → ℕ) → DCode} {L b ρ e : (Fin r → ℕ) → ℕ}
    (hc : DCReg c) (hL : RegComp r L) (hb : RegComp r b) (hρ : RegComp r ρ)
    (he : RegComp r e) :
    DCReg (fun y => dcAnd (c y) (L y) (b y) (ρ y) (e y)) := by
  have h2p : RegComp r (fun y => 2 * (c y).p) :=
    RegComp.mul (RegComp.const r 2) hc.p
  have h2p1 : RegComp r (fun y => 2 * (c y).p + 1) :=
    RegComp.add h2p (RegComp.const r 1)
  have hcs := regComp_codeMap (· * uniformBarringtonConjugatorS) hc.ac
  have hct := regComp_codeMap (· * uniformBarringtonConjugatorT) hc.ac
  have hrev : RegComp r (fun y => L y - 1 - ρ y) :=
    RegComp.sub (RegComp.sub hL (RegComp.const r 1)) hρ
  unfold dcAnd
  refine ProjReg.ite (IndReg.eq hb (RegComp.const r 0))
    (DCReg.move hc h2p hcs he hρ (RegComp.const r 0)) ?_
  refine ProjReg.ite (IndReg.eq hb (RegComp.const r 1))
    (DCReg.move hc h2p1 hct he hρ (RegComp.const r 0)) ?_
  refine ProjReg.ite (IndReg.eq hb (RegComp.const r 2))
    (DCReg.move hc h2p hcs he hrev (RegComp.const r 1)) ?_
  refine ProjReg.ite (IndReg.eq hb (RegComp.const r 3))
    (DCReg.move hc h2p1 hct he hrev (RegComp.const r 1)) ?_
  exact DCReg.withPBig hc

theorem DCReg.or {c : (Fin r → ℕ) → DCode} {L b ρ e : (Fin r → ℕ) → ℕ}
    (hc : DCReg c) (hL : RegComp r L) (hb : RegComp r b) (hρ : RegComp r ρ)
    (he : RegComp r e) :
    DCReg (fun y => dcOr (c y) (L y) (b y) (ρ y) (e y)) := by
  have h2p : RegComp r (fun y => 2 * (c y).p) :=
    RegComp.mul (RegComp.const r 2) hc.p
  have h2p1 : RegComp r (fun y => 2 * (c y).p + 1) :=
    RegComp.add h2p (RegComp.const r 1)
  have hcs := regComp_codeMap (· * uniformBarringtonConjugatorS) hc.ac
  have hct := regComp_codeMap (· * uniformBarringtonConjugatorT) hc.ac
  have hrev : RegComp r (fun y => L y - 1 - ρ y) :=
    RegComp.sub (RegComp.sub hL (RegComp.const r 1)) hρ
  unfold dcOr
  refine ProjReg.ite (IndReg.eq hb (RegComp.const r 0))
    (ProjReg.ite (IndReg.eq hρ (RegComp.const r 0)) (DCReg.withKBig hc)
      (DCReg.withPBig hc)) ?_
  refine ProjReg.ite (IndReg.eq hb (RegComp.const r 1))
    (DCReg.move hc h2p1 hct he hρ (RegComp.const r 0)) ?_
  refine ProjReg.ite (IndReg.eq hb (RegComp.const r 2))
    (DCReg.move hc h2p hcs he hρ (RegComp.const r 0)) ?_
  refine ProjReg.ite (IndReg.eq hb (RegComp.const r 3))
    (DCReg.move hc h2p1 hct he hrev (RegComp.const r 1)) ?_
  refine ProjReg.ite (IndReg.eq hb (RegComp.const r 4))
    (DCReg.move hc h2p hcs he hrev (RegComp.const r 1)) ?_
  exact DCReg.withPBig hc

/-- The coded descent step is register computable, whenever the label of the
current node is (Holzer, 2002, Theorem 8). -/
theorem DCReg.step {lab : (Fin r → ℕ) → ℕ → ℕ} {c : (Fin r → ℕ) → DCode}
    (hc : DCReg c) (hl : RegComp r (fun y => lab y (c y).p)) :
    DCReg (fun y => dcStep (lab y) (c y)) := by
  have hL : RegComp r (fun y => (c y).big / 8) :=
    RegComp.div hc.big (RegComp.const r 8)
  have hb : RegComp r (fun y => (c y).j / ((c y).big / 8)) := RegComp.div hc.j hL
  have hρ : RegComp r (fun y => (c y).j % ((c y).big / 8)) := RegComp.mod hc.j hL
  have hk1 : IndReg (fun y => (c y).k = 1 ∨ (c y).big < 8) :=
    IndReg.or (IndReg.eq hc.k (RegComp.const r 1))
      (IndReg.lt hc.big (RegComp.const r 8))
  have he1 : IndReg (fun y => (c y).e = 1) := IndReg.eq hc.e (RegComp.const r 1)
  unfold dcStep
  dsimp only
  refine ProjReg.ite hk1 (DCReg.withBig hc) ?_
  refine ProjReg.ite (IndReg.eq hl (RegComp.const r 3)) ?_ ?_
  · refine ProjReg.ite (IndReg.eq hb (RegComp.const r 0)) ?_ (DCReg.withPBig hc)
    exact DCReg.move hc (RegComp.mul (RegComp.const r 2) hc.p) hc.ac
      (RegComp.sub (RegComp.const r 1) hc.e) hρ (RegComp.const r 0)
  refine ProjReg.ite (IndReg.eq hl (RegComp.const r 4)) ?_ ?_
  · exact ProjReg.ite he1 (DCReg.or hc hL hb hρ (RegComp.const r 0))
      (DCReg.and hc hL hb hρ (RegComp.const r 0))
  refine ProjReg.ite (IndReg.eq hl (RegComp.const r 5)) ?_ (DCReg.withBig hc)
  exact ProjReg.ite he1 (DCReg.and hc hL hb hρ (RegComp.const r 1))
    (DCReg.or hc hL hb hρ (RegComp.const r 1))

/-- The coded descriptor of a state is register computable
(Holzer, 2002, Theorem 8). -/
theorem DCReg.out {lab : (Fin r → ℕ) → ℕ → ℕ} {c : (Fin r → ℕ) → DCode}
    (hc : DCReg c) (hl : RegComp r (fun y => lab y (c y).p)) :
    TReg (fun y => dcOut (lab y) (c y)) := by
  have hcode : RegComp r (fun _ => uniformPermCode 1) := RegComp.const r _
  have hq1 := regComp_permCodeQ hc.s (RegComp.const r 1) hc.ac
  have hu : RegComp r (fun y => if lab y (c y).p = 2 then 1 - (c y).e else (c y).e) :=
    RegComp.ite (IndReg.eq hl (RegComp.const r 2))
      (RegComp.sub (RegComp.const r 1) hc.e) hc.e
  have hq2 := regComp_permCodeQ hc.s hu hc.ac
  have hqa := regComp_permCodeQ hc.s hc.e hc.ac
  have hqb := regComp_permCodeQ hc.s (RegComp.sub (RegComp.const r 1) hc.e) hc.ac
  unfold dcOut
  refine ProjReg.ite (IndReg.eq hc.k (RegComp.const r 1))
    (TReg.mk (RegComp.const r 0) (RegComp.const r 0) hq1 hq1) ?_
  refine ProjReg.ite (IndReg.not (IndReg.eq hc.j (RegComp.const r 0)))
    (TReg.mk (RegComp.const r 0) (RegComp.const r 0) hcode hcode) ?_
  refine ProjReg.ite
    (IndReg.or (IndReg.eq hl (RegComp.const r 1)) (IndReg.eq hl (RegComp.const r 2)))
    (TReg.mk (RegComp.const r 0) (RegComp.const r 0) hq2 hq2) ?_
  exact ProjReg.ite (IndReg.le (RegComp.const r 6) hl)
    (TReg.mk (RegComp.const r 1) (RegComp.sub hl (RegComp.const r 6)) hqa hqb)
    (TReg.mk (RegComp.const r 0) (RegComp.const r 0) hcode hcode)


end

end Agafonov.Holzer
