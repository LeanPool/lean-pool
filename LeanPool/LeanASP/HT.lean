/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Formula

/-!
# Here-and-there logic and equilibrium models

Pearce's equilibrium logic gives the stable-model semantics a purely logical
reading: answer sets are the *minimal* here-and-there models of a set of
formulas. This file builds that layer and proves it agrees with
`IsStableModel` on normal programs.

An HT interpretation is a pair `(H, T)` of interpretations with `H ⊆ T`:
`H` is what is *here* (verified), `T` what is *there* (assumed). Atoms are
read in `H`; anything under a negation, and the second component of an
implication or equivalence, is read in `T`. That is the whole difference
between HT and classical logic, and it is why `φ → ψ` cannot be `¬φ ∨ ψ`
here — hence the primitive `Formula.imp`.

* `htEval`                    — HT evaluation, `Bool`-valued and executable.
* `htEval_there`              — `(T, T)` evaluation is classical evaluation.
* `htEval_persist`            — persistence: `(H,T) ⊨ φ → (T,T) ⊨ φ`.
* `htEval_congr`              — only membership in `H` matters.
* `htEval_bodyFormulaOf`      — HT reading of a rule body.
* `htEval_imp`, `htModels_append`, `htModels_total` — working lemmas.
* `Program.toFormulas`        — a normal rule as the implication `body → head`.
* `htModels_toFormulas`       — `(H,T) ⊨ P` iff `H` models the reduct `P^T`
                                and `T` models `P`. The bridge to Gelfond–Lifschitz.
* `IsEquilibrium`             — total HT model with no strictly smaller HT model.
* `equilibrium_iff_stable`    — **equilibrium models = stable models**.
* `IsEquilibriumDec`          — decision procedure, `equilibriumDec_iff`.
* `Formula.atoms`, `htEval_agree` — an equilibrium model invents no atoms.
* `equilibriumModels`         — enumerator for *any* formula set, with
                                `equilibriumModels_sound` / `_complete`.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-! ## HT evaluation. -/

/-- `htEval H T φ` is `(H, T) ⊨ φ`. Atoms are read in the *here* world `H`;
    negation and the classical component of `→`/`↔` are read in `T`. -/
def htEval (H T : Interp α) : Formula α → Bool
  | .atom a   => decide (a ∈ H)
  | .fls      => false
  | .neg φ    => !φ.eval T
  | .conj φ ψ => htEval H T φ && htEval H T ψ
  | .disj φ ψ => htEval H T φ || htEval H T ψ
  | .imp φ ψ  => (!htEval H T φ || htEval H T ψ) && (!φ.eval T || ψ.eval T)
  | .iff φ ψ  => (htEval H T φ == htEval H T ψ) && (φ.eval T == ψ.eval T)

/-- In the *total* HT interpretation `(T, T)` the semantics collapses to the
    classical one. This is what licenses reading `¬φ` in `T` alone. -/
theorem htEval_there (T : Interp α) (φ : Formula α) : htEval T T φ = φ.eval T := by
  induction φ with
  | atom a => rfl
  | fls => rfl
  | neg φ _ => rfl
  | conj φ ψ ihφ ihψ => show (htEval T T φ && htEval T T ψ) = _; rw [ihφ, ihψ]; rfl
  | disj φ ψ ihφ ihψ => show (htEval T T φ || htEval T T ψ) = _; rw [ihφ, ihψ]; rfl
  | imp φ ψ ihφ ihψ =>
      show ((!htEval T T φ || htEval T T ψ) && (!φ.eval T || ψ.eval T)) = _
      rw [ihφ, ihψ]
      show ((!φ.eval T || ψ.eval T) && (!φ.eval T || ψ.eval T)) = (!φ.eval T || ψ.eval T)
      exact Bool.and_self _
  | iff φ ψ ihφ ihψ =>
      show ((htEval T T φ == htEval T T ψ) && (φ.eval T == ψ.eval T)) = _
      rw [ihφ, ihψ]
      show ((φ.eval T == ψ.eval T) && (φ.eval T == ψ.eval T)) = (φ.eval T == ψ.eval T)
      exact Bool.and_self _

/-- **Persistence.** What holds here also holds there. -/
theorem htEval_persist {H T : Interp α} (hHT : ∀ x ∈ H, x ∈ T) (φ : Formula α)
    (h : htEval H T φ = true) : φ.eval T = true := by
  induction φ with
  | atom a => exact decide_eq_true (hHT a (of_decide_eq_true h))
  | fls => exact absurd h (by simp [htEval])
  | neg φ _ => exact h
  | conj φ ψ ihφ ihψ =>
      have := Bool.and_eq_true _ _ |>.mp h
      show (φ.eval T && ψ.eval T) = true
      exact Bool.and_eq_true _ _ |>.mpr ⟨ihφ this.1, ihψ this.2⟩
  | disj φ ψ ihφ ihψ =>
      show (φ.eval T || ψ.eval T) = true
      rcases Bool.or_eq_true _ _ |>.mp h with h' | h'
      · exact Bool.or_eq_true _ _ |>.mpr (.inl (ihφ h'))
      · exact Bool.or_eq_true _ _ |>.mpr (.inr (ihψ h'))
  | imp φ ψ _ _ => exact (Bool.and_eq_true _ _ |>.mp h).2
  | iff φ ψ _ _ => exact (Bool.and_eq_true _ _ |>.mp h).2

/-- The *here* world is inspected only through membership. -/
theorem htEval_congr {H H' T : Interp α} (h : ∀ x, x ∈ H ↔ x ∈ H') (φ : Formula α) :
    htEval H T φ = htEval H' T φ := by
  induction φ with
  | atom a => exact decide_eq_decide.mpr (h a)
  | fls => rfl
  | neg φ _ => rfl
  | conj φ ψ ihφ ihψ =>
      show (htEval H T φ && htEval H T ψ) = (htEval H' T φ && htEval H' T ψ)
      rw [ihφ, ihψ]
  | disj φ ψ ihφ ihψ =>
      show (htEval H T φ || htEval H T ψ) = (htEval H' T φ || htEval H' T ψ)
      rw [ihφ, ihψ]
  | imp φ ψ ihφ ihψ =>
      show ((!htEval H T φ || htEval H T ψ) && _) = ((!htEval H' T φ || htEval H' T ψ) && _)
      rw [ihφ, ihψ]
  | iff φ ψ ihφ ihψ =>
      show ((htEval H T φ == htEval H T ψ) && _) = ((htEval H' T φ == htEval H' T ψ) && _)
      rw [ihφ, ihψ]

/-! ## Conjunctions and rule bodies in HT. -/

theorem htEval_atom (H T : Interp α) (a : α) :
    htEval H T (Formula.atom a) = decide (a ∈ H) := rfl

/-- The HT reading of an implication: it must hold *here* and *there*. -/
theorem htEval_imp (H T : Interp α) (φ ψ : Formula α) :
    htEval H T (Formula.imp φ ψ) = true ↔
      ((htEval H T φ = true → htEval H T ψ = true) ∧ (φ.eval T = true → ψ.eval T = true)) := by
  show ((!htEval H T φ || htEval H T ψ) && (!φ.eval T || ψ.eval T)) = true ↔ _
  cases htEval H T φ <;> cases htEval H T ψ <;> cases φ.eval T <;> cases ψ.eval T <;> simp

theorem htEval_conjAll (H T : Interp α) (l : List (Formula α)) :
    htEval H T (Formula.conjAll l) = true ↔ ∀ φ ∈ l, htEval H T φ = true := by
  induction l with
  | nil => simp [Formula.conjAll, Formula.tru, htEval, Formula.eval]
  | cons φ l ih =>
      show (htEval H T φ && htEval H T (Formula.conjAll l)) = true ↔ _
      simp [Bool.and_eq_true, ih]

theorem htEval_disjAll (H T : Interp α) (l : List (Formula α)) :
    htEval H T (Formula.disjAll l) = true ↔ ∃ φ ∈ l, htEval H T φ = true := by
  induction l with
  | nil => simp [Formula.disjAll, htEval]
  | cons φ l ih =>
      show (htEval H T φ || htEval H T (Formula.disjAll l)) = true ↔ _
      simp [Bool.or_eq_true, ih]

/-- The HT reading of a rule body: positive atoms *here*, negative atoms
    *there*. This is exactly the firing condition of the reduced rule. -/
theorem htEval_bodyFormulaOf (pos neg : List α) (H T : Interp α) :
    htEval H T (bodyFormulaOf pos neg) = true
      ↔ ((∀ p ∈ pos, p ∈ H) ∧ (∀ n ∈ neg, n ∉ T)) := by
  rw [bodyFormulaOf, htEval_conjAll]
  constructor
  · intro h
    refine ⟨fun p hp => ?_, fun n hn => ?_⟩
    · have := h (Formula.atom p)
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p, hp, rfl⟩)))
      simpa [htEval] using this
    · have := h (Formula.neg (Formula.atom n))
        (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨n, hn, rfl⟩)))
      simpa [htEval, Formula.eval] using this
  · rintro ⟨hp, hn⟩ φ hφ
    rcases List.mem_append.mp hφ with h | h
    · rcases List.mem_map.mp h with ⟨p, hpm, rfl⟩
      simpa [htEval] using hp p hpm
    · rcases List.mem_map.mp h with ⟨n, hnm, rfl⟩
      simpa [htEval, Formula.eval] using hn n hnm

theorem htEval_bodyFormula (r : Rule α) (H T : Interp α) :
    htEval H T r.bodyFormula = true ↔ ((∀ p ∈ r.pos, p ∈ H) ∧ (∀ n ∈ r.neg, n ∉ T)) :=
  htEval_bodyFormulaOf r.pos r.neg H T

/-! ## Programs as formulas. -/

/-- A normal rule as the implication `body → head`. -/
def Rule.toFormula (r : Rule α) : Formula α :=
  Formula.imp r.bodyFormula (Formula.atom r.head)

/-- A normal program as a set of implications. -/
def Program.toFormulas (P : Program α) : List (Formula α) := P.map Rule.toFormula

/-- `H` and `T` HT-satisfy every formula of `Γ`. -/
def HTModels (H T : Interp α) (Γ : List (Formula α)) : Prop :=
  ∀ φ ∈ Γ, htEval H T φ = true

instance (H T : Interp α) (Γ : List (Formula α)) : Decidable (HTModels H T Γ) := by
  unfold HTModels; exact inferInstance

/-- The classical reading of `Γ` is its total HT reading. -/
theorem htModels_there (T : Interp α) (Γ : List (Formula α)) :
    HTModels T T Γ ↔ Sat T Γ := by
  constructor <;> intro h φ hφ
  · rw [← htEval_there]; exact h φ hφ
  · rw [htEval_there]; exact h φ hφ

/-- HT models of a union are the HT models of both parts. -/
theorem htModels_append (H T : Interp α) (Γ Δ : List (Formula α)) :
    HTModels H T (Γ ++ Δ) ↔ (HTModels H T Γ ∧ HTModels H T Δ) := by
  constructor
  · intro h
    exact ⟨fun φ hφ => h φ (List.mem_append.mpr (.inl hφ)),
           fun φ hφ => h φ (List.mem_append.mpr (.inr hφ))⟩
  · rintro ⟨h₁, h₂⟩ φ hφ
    rcases List.mem_append.mp hφ with h | h
    · exact h₁ φ h
    · exact h₂ φ h

/-- Persistence, for a whole formula set. -/
theorem htModels_total {H T : Interp α} {Γ : List (Formula α)}
    (hHT : ∀ x ∈ H, x ∈ T) (h : HTModels H T Γ) : HTModels T T Γ := by
  intro φ hφ
  rw [htEval_there]
  exact htEval_persist hHT φ (h φ hφ)

/-- **The bridge to Gelfond–Lifschitz.** `(H, T)` is an HT model of a normal
    program exactly when `H` models the reduct `P^T` and `T` models `P`. -/
theorem htModels_toFormulas (P : Program α) (H T : Interp α) :
    HTModels H T P.toFormulas ↔ Models (reduct P T) H ∧ Models P T := by
  constructor
  · intro h
    have key : ∀ r ∈ P,
        ((htEval H T r.bodyFormula = true → r.head ∈ H)
          ∧ (r.bodyFormula.eval T = true → r.head ∈ T)) := by
      intro r hr
      have hf := h r.toFormula (List.mem_map.mpr ⟨r, hr, rfl⟩)
      rw [Rule.toFormula] at hf
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true _ _ |>.mp hf
      refine ⟨fun hb => ?_, fun hb => ?_⟩
      · rcases Bool.or_eq_true _ _ |>.mp h₁ with h' | h'
        · simp [hb] at h'
        · exact of_decide_eq_true h'
      · rcases Bool.or_eq_true _ _ |>.mp h₂ with h' | h'
        · simp [hb] at h'
        · exact of_decide_eq_true h'
    refine ⟨?_, ?_⟩
    · intro r' hr' hf'
      obtain ⟨r, hr, hneg, heq⟩ := (mem_reduct_iff P T r').mp hr'
      have hb : htEval H T r.bodyFormula = true :=
        (htEval_bodyFormula r H T).mpr ⟨fun p hp => hf'.1 p (by rw [heq]; exact hp), hneg⟩
      rw [heq]; exact (key r hr).1 hb
    · intro r hr hf
      exact (key r hr).2 ((eval_bodyFormula r T).mpr hf)
  · rintro ⟨hR, hP⟩ φ hφ
    rcases List.mem_map.mp hφ with ⟨r, hr, rfl⟩
    rw [Rule.toFormula]
    refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
    · cases hb : htEval H T r.bodyFormula with
      | false => simp
      | true =>
          obtain ⟨hpos, hneg⟩ := (htEval_bodyFormula r H T).mp hb
          have hr' : ({ r with neg := [] } : Rule α) ∈ reduct P T :=
            (mem_reduct_iff P T _).mpr ⟨r, hr, hneg, rfl⟩
          have := hR _ hr' ⟨hpos, fun n hn => by cases hn⟩
          simpa [htEval] using decide_eq_true this
    · cases hb : r.bodyFormula.eval T with
      | false => simp
      | true =>
          have := hP r hr ((eval_bodyFormula r T).mp hb)
          simpa [Formula.eval] using decide_eq_true this

/-! ## Equilibrium models. -/

/-- `T` is an equilibrium model of `Γ`: it is a total HT model and admits no
    strictly smaller here-world. -/
def IsEquilibrium (Γ : List (Formula α)) (T : Interp α) : Prop :=
  HTModels T T Γ ∧ ∀ H : Interp α, (∀ x ∈ H, x ∈ T) → HTModels H T Γ → ∀ x ∈ T, x ∈ H

/-- **Equilibrium logic captures the stable-model semantics.** For a normal
    program, the equilibrium models of `{body → head}` are exactly the stable
    models. Pearce's theorem, over `Program.toFormulas`. -/
theorem equilibrium_iff_stable (P : Program α) (T : Interp α) :
    IsEquilibrium P.toFormulas T ↔ IsStableModel P T := by
  constructor
  · rintro ⟨hTot, hMin⟩
    obtain ⟨hRT, hPT⟩ := (htModels_toFormulas P T T).mp hTot
    have hsub : ∀ x ∈ leastModel (reduct P T), x ∈ T :=
      leastModel_subset_model_positive hRT (reduct_isPositive P T)
    have hHT : HTModels (leastModel (reduct P T)) T P.toFormulas :=
      (htModels_toFormulas P _ T).mpr ⟨leastModel_is_model (reduct P T), hPT⟩
    exact (equiv_iff T (leastModel (reduct P T))).mpr ⟨hMin _ hsub hHT, hsub⟩
  · intro hS
    have hPT : Models P T := stable_implies_models hS
    have hRT : Models (reduct P T) T := (models_iff_models_reduct P T).mp hPT
    refine ⟨(htModels_toFormulas P T T).mpr ⟨hRT, hPT⟩, ?_⟩
    intro H _ hH
    exact stable_le_models_reduct hS ((htModels_toFormulas P H T).mp hH).1

/-! ## Deciding equilibrium.

`IsEquilibrium` quantifies over all interpretations `H`. Only the subsets of
`T` matter, and `htEval` sees `H` only through membership, so enumerating
`allSubsets T` decides it. -/

/-- Executable form of `IsEquilibrium`. -/
def IsEquilibriumDec (Γ : List (Formula α)) (T : Interp α) : Bool :=
  decide (HTModels T T Γ) &&
    (List.allSubsets T).all fun H => !decide (HTModels H T Γ) || decide (∀ x ∈ T, x ∈ H)

theorem htModels_congr {H H' T : Interp α} {Γ : List (Formula α)}
    (h : ∀ x, x ∈ H ↔ x ∈ H') (hH : HTModels H T Γ) : HTModels H' T Γ := by
  intro φ hφ
  rw [← htEval_congr h φ]
  exact hH φ hφ

theorem equilibriumDec_iff (Γ : List (Formula α)) (T : Interp α) :
    IsEquilibriumDec Γ T = true ↔ IsEquilibrium Γ T := by
  rw [IsEquilibriumDec, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hTot, hAll⟩
    refine ⟨of_decide_eq_true hTot, fun H hsub hH => ?_⟩
    obtain ⟨J, hJmem, hJeq⟩ := exists_mem_allSubsets T H hsub
    obtain ⟨h₁, h₂⟩ := (equiv_iff H J).mp hJeq
    have hJ : HTModels J T Γ := htModels_congr (fun x => ⟨h₁ x, h₂ x⟩) hH
    have := hAll J hJmem
    rcases Bool.or_eq_true _ _ |>.mp this with h' | h'
    · exact absurd (decide_eq_true hJ) (by simpa using h')
    · exact fun x hx => h₂ x (of_decide_eq_true h' x hx)
  · rintro ⟨hTot, hMin⟩
    refine ⟨decide_eq_true hTot, fun J hJ => ?_⟩
    by_cases hHT : HTModels J T Γ
    · have hsub : ∀ x ∈ J, x ∈ T := mem_allSubsets_subset hJ
      exact Bool.or_eq_true _ _ |>.mpr (.inr (decide_eq_true (hMin J hsub hHT)))
    · exact Bool.or_eq_true _ _ |>.mpr (.inl (by simp [hHT]))

/-! ## Equilibrium models on the running examples.

`p ← p.` is the standard witness that HT minimality is stronger than
classical minimality: `({}, {p})` is an HT model of `p → p`, so `{p}` is not
in equilibrium, even though it is a classical (and supported) model. -/

/-- The HT counter-model that kills `{p}` for `p ← p.`: nothing is verified
    *here*, yet the implication still holds. -/
example : HTModels [] ["p"] loopProgram.toFormulas := by decide

/-! ## Which atoms a formula can see.

Equilibrium models cannot invent atoms: an atom nobody mentions can be
deleted from the *here* world without changing any truth value, and
minimality then rules the interpretation out. This is what makes the
equilibrium models of a finite formula set enumerable. -/

/-- The atoms occurring in a formula. -/
def Formula.atoms : Formula α → List α
  | atom a => [a]
  | fls => []
  | neg φ => φ.atoms
  | conj φ ψ => φ.atoms ++ ψ.atoms
  | disj φ ψ => φ.atoms ++ ψ.atoms
  | imp φ ψ => φ.atoms ++ ψ.atoms
  | iff φ ψ => φ.atoms ++ ψ.atoms

/-- The atoms of a formula set. -/
def formulasAtoms (Γ : List (Formula α)) : List α := Γ.flatMap Formula.atoms

/-- Two *here* worlds that agree on the atoms of `φ` evaluate it alike. -/
theorem htEval_agree {H H' T : Interp α} (φ : Formula α)
    (h : ∀ a ∈ φ.atoms, (a ∈ H ↔ a ∈ H')) : htEval H T φ = htEval H' T φ := by
  induction φ with
  | atom a => exact decide_eq_decide.mpr (h a (List.mem_cons_self))
  | fls => rfl
  | neg φ _ => rfl
  | conj φ ψ ihφ ihψ =>
      show (htEval H T φ && htEval H T ψ) = (htEval H' T φ && htEval H' T ψ)
      rw [ihφ fun a ha => h a (List.mem_append.mpr (.inl ha)),
          ihψ fun a ha => h a (List.mem_append.mpr (.inr ha))]
  | disj φ ψ ihφ ihψ =>
      show (htEval H T φ || htEval H T ψ) = (htEval H' T φ || htEval H' T ψ)
      rw [ihφ fun a ha => h a (List.mem_append.mpr (.inl ha)),
          ihψ fun a ha => h a (List.mem_append.mpr (.inr ha))]
  | imp φ ψ ihφ ihψ =>
      show ((!htEval H T φ || htEval H T ψ) && _) = ((!htEval H' T φ || htEval H' T ψ) && _)
      rw [ihφ fun a ha => h a (List.mem_append.mpr (.inl ha)),
          ihψ fun a ha => h a (List.mem_append.mpr (.inr ha))]
  | iff φ ψ ihφ ihψ =>
      show ((htEval H T φ == htEval H T ψ) && _) = ((htEval H' T φ == htEval H' T ψ) && _)
      rw [ihφ fun a ha => h a (List.mem_append.mpr (.inl ha)),
          ihψ fun a ha => h a (List.mem_append.mpr (.inr ha))]

/-- An equilibrium model contains only atoms the formulas mention. -/
theorem equilibrium_subset_atoms {Γ : List (Formula α)} {T : Interp α}
    (hE : IsEquilibrium Γ T) : ∀ x ∈ T, x ∈ formulasAtoms Γ := by
  intro x hx
  by_cases hmem : x ∈ formulasAtoms Γ
  · exact hmem
  · exfalso
    have hHT : HTModels (delAtom T x) T Γ := by
      intro φ hφ
      have hagree : ∀ a ∈ φ.atoms, (a ∈ delAtom T x ↔ a ∈ T) := by
        intro a ha
        have hmemA : a ∈ formulasAtoms Γ := List.mem_flatMap.mpr ⟨φ, hφ, ha⟩
        have hax : a ≠ x := fun hax => hmem (hax ▸ hmemA)
        exact ⟨fun h => (mem_delAtom.mp h).1, fun h => mem_delAtom.mpr ⟨h, hax⟩⟩
      rw [htEval_agree φ hagree]
      exact hE.1 φ hφ
    exact not_mem_delAtom T x (hE.2 _ (delAtom_subset T x) hHT x hx)

/-- Every equilibrium model of `Γ`, over the atoms `Γ` mentions. This is a
    solver for the whole extended language: choice rules, cardinality and
    weight constraints and disjunction all reduce to formulas. -/
def equilibriumModels (Γ : List (Formula α)) : List (Interp α) :=
  (List.allSubsets (formulasAtoms Γ).eraseDups).filter (IsEquilibriumDec Γ ·)

theorem mem_equilibriumModels_iff (Γ : List (Formula α)) (T : Interp α) :
    T ∈ equilibriumModels Γ ↔
      T ∈ List.allSubsets (formulasAtoms Γ).eraseDups ∧ IsEquilibrium Γ T := by
  unfold equilibriumModels
  rw [List.mem_filter]
  exact ⟨fun ⟨h, hE⟩ => ⟨h, (equilibriumDec_iff Γ T).mp hE⟩,
         fun ⟨h, hE⟩ => ⟨h, (equilibriumDec_iff Γ T).mpr hE⟩⟩

theorem equilibriumModels_sound (Γ : List (Formula α)) :
    ∀ T ∈ equilibriumModels Γ, IsEquilibrium Γ T :=
  fun _ h => ((mem_equilibriumModels_iff Γ _).mp h).2

/-- Equilibrium is invariant under set-equality of the interpretation. -/
theorem isEquilibrium_congr {Γ : List (Formula α)} {T T' : Interp α}
    (h : Interp.equiv T T' = true) (hE : IsEquilibrium Γ T) : IsEquilibrium Γ T' := by
  obtain ⟨hTT', hT'T⟩ := (equiv_iff T T').mp h
  have hht : ∀ (H : Interp α) (φ : Formula α),
      htEval H T φ = htEval H T' φ := by
    intro H φ
    have : ∀ (X Y : Interp α), (∀ a, a ∈ X ↔ a ∈ Y) → ∀ ψ : Formula α, ψ.eval X = ψ.eval Y := by
      intro X Y hXY ψ
      induction ψ with
      | atom a => exact decide_eq_decide.mpr (hXY a)
      | fls => rfl
      | neg ψ ih => show (!ψ.eval X) = (!ψ.eval Y); rw [ih]
      | conj ψ χ ihψ ihχ => show (ψ.eval X && χ.eval X) = _; rw [ihψ, ihχ]; rfl
      | disj ψ χ ihψ ihχ => show (ψ.eval X || χ.eval X) = _; rw [ihψ, ihχ]; rfl
      | imp ψ χ ihψ ihχ => show (!ψ.eval X || χ.eval X) = _; rw [ihψ, ihχ]; rfl
      | iff ψ χ ihψ ihχ => show (ψ.eval X == χ.eval X) = _; rw [ihψ, ihχ]; rfl
    have hTT'eval := this T T' (fun a => ⟨hTT' a, hT'T a⟩)
    induction φ with
    | atom a => rfl
    | fls => rfl
    | neg φ _ => show (!φ.eval T) = (!φ.eval T'); rw [hTT'eval]
    | conj φ ψ ihφ ihψ => show (htEval H T φ && _) = (htEval H T' φ && _); rw [ihφ, ihψ]
    | disj φ ψ ihφ ihψ => show (htEval H T φ || _) = (htEval H T' φ || _); rw [ihφ, ihψ]
    | imp φ ψ ihφ ihψ =>
        show ((!htEval H T φ || htEval H T ψ) && (!φ.eval T || ψ.eval T))
           = ((!htEval H T' φ || htEval H T' ψ) && (!φ.eval T' || ψ.eval T'))
        rw [ihφ, ihψ, hTT'eval φ, hTT'eval ψ]
    | iff φ ψ ihφ ihψ =>
        show ((htEval H T φ == htEval H T ψ) && (φ.eval T == ψ.eval T))
           = ((htEval H T' φ == htEval H T' ψ) && (φ.eval T' == ψ.eval T'))
        rw [ihφ, ihψ, hTT'eval φ, hTT'eval ψ]
  constructor
  · intro φ hφ
    have h1 : htEval T' T' φ = htEval T' T φ := (hht T' φ).symm
    have h2 : htEval T' T φ = htEval T T φ :=
      htEval_agree φ (fun a _ => ⟨hT'T a, hTT' a⟩)
    rw [h1, h2]
    exact hE.1 φ hφ
  · intro H hH hHT x hx
    refine hE.2 H (fun y hy => hT'T y (hH y hy)) (fun φ hφ => ?_) x (hT'T x hx)
    rw [hht H φ]
    exact hHT φ hφ

theorem equilibriumModels_complete (Γ : List (Formula α)) {T : Interp α}
    (hE : IsEquilibrium Γ T) : ∃ T' ∈ equilibriumModels Γ, Interp.equiv T T' = true := by
  obtain ⟨T', hmem, heq⟩ :=
    exists_mem_allSubsets (formulasAtoms Γ).eraseDups T
      fun x hx => mem_eraseDups.mpr (equilibrium_subset_atoms hE x hx)
  exact ⟨T', (mem_equilibriumModels_iff Γ T').mpr ⟨hmem, isEquilibrium_congr heq hE⟩, heq⟩

theorem equilibriumModels_correct (Γ : List (Formula α)) (T : Interp α) :
    (∃ T' ∈ equilibriumModels Γ, Interp.equiv T T' = true) ↔ IsEquilibrium Γ T := by
  refine ⟨?_, equilibriumModels_complete Γ⟩
  rintro ⟨T', hT', hTT'⟩
  exact isEquilibrium_congr (equiv_symm hTT') (equilibriumModels_sound Γ T' hT')

-- The equilibrium solver agrees with `Program.stableModels` on normal programs.

end LeanASP
