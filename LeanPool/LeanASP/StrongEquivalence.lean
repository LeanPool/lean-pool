/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.HT

/-!
# Strong equivalence

Two programs are *strongly equivalent* when they can be swapped for one
another inside any larger program without changing the answer sets. Ordinary
equivalence — same answer sets — is not enough: `p ← q.` and `q ← p.` have
the same answer sets (only `∅`), but adding `p.` separates them.

Lifschitz, Pearce and Valverde identified the right criterion: strong
equivalence *is* equivalence in the logic of here-and-there. That is the
theorem this file proves, in both directions.

* `HTEquiv` — the same HT models, for every `H ⊆ T`.
* `StronglyEquiv` — interchangeable in every context.
* `htEquiv_stronglyEquiv` — the easy direction.
* `not_stronglyEquiv_of_ht` — the construction: from a distinguishing HT
  model, a context that separates the two programs.
* `stronglyEquiv_iff_htEquiv` — **strong equivalence = HT equivalence**.
-/

@[expose] public section

namespace LeanASP

variable {α : Type} [DecidableEq α]

/-- `Γ` and `Δ` have the same here-and-there models. -/
def HTEquiv (Γ Δ : List (Formula α)) : Prop :=
  ∀ H T : Interp α, (∀ x ∈ H, x ∈ T) → (HTModels H T Γ ↔ HTModels H T Δ)

/-- `Γ` and `Δ` may be exchanged inside any context without changing the
    equilibrium models. -/
def StronglyEquiv (Γ Δ : List (Formula α)) : Prop :=
  ∀ (Ctx : List (Formula α)) (T : Interp α),
    IsEquilibrium (Γ ++ Ctx) T ↔ IsEquilibrium (Δ ++ Ctx) T

/-! ## The easy direction. -/

theorem htEquiv_equilibrium {Γ Δ : List (Formula α)} (h : HTEquiv Γ Δ)
    (Ctx : List (Formula α)) (T : Interp α) (hE : IsEquilibrium (Γ ++ Ctx) T) :
    IsEquilibrium (Δ ++ Ctx) T := by
  obtain ⟨hTot, hMin⟩ := hE
  obtain ⟨hΓ, hCtx⟩ := (htModels_append T T Γ Ctx).mp hTot
  refine ⟨(htModels_append T T Δ Ctx).mpr ⟨(h T T (fun _ hx => hx)).mp hΓ, hCtx⟩, ?_⟩
  intro H hHT hH
  obtain ⟨hHΔ, hHCtx⟩ := (htModels_append H T Δ Ctx).mp hH
  exact hMin H hHT ((htModels_append H T Γ Ctx).mpr ⟨(h H T hHT).mpr hHΔ, hHCtx⟩)

theorem htEquiv_stronglyEquiv {Γ Δ : List (Formula α)} (h : HTEquiv Γ Δ) :
    StronglyEquiv Γ Δ :=
  fun Ctx T => ⟨htEquiv_equilibrium h Ctx T,
    htEquiv_equilibrium (fun H T hHT => (h H T hHT).symm) Ctx T⟩

/-! ## The construction.

Given an HT model that tells `Γ` and `Δ` apart, we build a context in which
one has `T` as an equilibrium model and the other does not. Two contexts are
needed. When `T` is not even a classical model of `Δ`, the facts of `T` are
enough. Otherwise the context asserts the atoms of `H` and makes all atoms of
`T \ H` interderivable, which leaves exactly two candidate here-worlds, `H`
and `T`. -/

/-- The context asserting every atom of `X`. -/
def factsOf (X : Interp α) : List (Formula α) := X.map Formula.atom

theorem htModels_factsOf (H T X : Interp α) :
    HTModels H T (factsOf X) ↔ ∀ x ∈ X, x ∈ H := by
  constructor
  · intro h x hx
    have := h (Formula.atom x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
    exact of_decide_eq_true this
  · rintro h φ hφ
    rcases List.mem_map.mp hφ with ⟨x, hx, rfl⟩
    exact decide_eq_true (h x hx)

/-- The context making every atom of `D` derivable from every other. -/
def clique (D : Interp α) : List (Formula α) :=
  D.flatMap fun c => D.map fun b => Formula.imp (Formula.atom c) (Formula.atom b)

theorem htModels_clique (H T D : Interp α) (hD : ∀ x ∈ D, x ∈ T) :
    HTModels H T (clique D) ↔ ∀ c ∈ D, c ∈ H → ∀ b ∈ D, b ∈ H := by
  constructor
  · intro h c hc hcH b hb
    have hmem : Formula.imp (Formula.atom c) (Formula.atom b) ∈ clique D :=
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
    have := (htEval_imp H T _ _).mp (h _ hmem)
    exact of_decide_eq_true (this.1 (decide_eq_true hcH))
  · intro h φ hφ
    rcases List.mem_flatMap.mp hφ with ⟨c, hc, hmem⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
    refine (htEval_imp H T _ _).mpr ⟨fun hcH => ?_, fun _ => ?_⟩
    · exact decide_eq_true (h c hc (of_decide_eq_true hcH) b hb)
    · exact decide_eq_true (hD b hb)

/-- **The separating context.** If `(H, T)` is an HT model of `Γ` but not of
    `Δ`, then `Γ` and `Δ` are not strongly equivalent. -/
theorem not_stronglyEquiv_of_ht {Γ Δ : List (Formula α)} {H T : Interp α}
    (hHT : ∀ x ∈ H, x ∈ T) (hΓ : HTModels H T Γ) (hΔ : ¬ HTModels H T Δ) :
    ¬ StronglyEquiv Γ Δ := by
  intro hSE
  by_cases hTΔ : HTModels T T Δ
  · -- `T` is a classical model of `Δ`, so `H` must be a proper subset of `T`
    have hne : ¬ ∀ x ∈ T, x ∈ H := by
      intro hTH
      exact hΔ (htModels_congr (fun x => ⟨fun hx => hTH x hx, fun hx => hHT x hx⟩) hTΔ)
    -- the context: the atoms of `H`, plus a clique on `T \ H`
    have hDT : ∀ x ∈ T.filter (fun y => decide (y ∉ H)), x ∈ T :=
      fun x hx => (List.mem_filter.mp hx).1
    have hDmem : ∀ x, x ∈ T.filter (fun y => decide (y ∉ H)) ↔ (x ∈ T ∧ x ∉ H) := by
      intro x; simp [List.mem_filter]
    let Ctx := factsOf H ++ clique (T.filter (fun y => decide (y ∉ H)))
    -- what the context says about a here-world below `T`
    have hCtxH : HTModels H T Ctx := by
      refine (htModels_append H T _ _).mpr ⟨(htModels_factsOf H T H).mpr fun _ hx => hx, ?_⟩
      refine (htModels_clique H T _ hDT).mpr fun c hc hcH b _ => ?_
      exact absurd hcH ((hDmem c).mp hc).2
    have hCtxT : HTModels T T Ctx := by
      refine (htModels_append T T _ _).mpr ⟨(htModels_factsOf T T H).mpr hHT, ?_⟩
      exact (htModels_clique T T _ hDT).mpr fun _ _ _ b hb => hDT b hb
    have hsplit : ∀ H' : Interp α, (∀ x ∈ H', x ∈ T) → HTModels H' T Ctx →
        (∀ x ∈ T, x ∈ H') ∨ (∀ x ∈ H', x ∈ H) := by
      intro H' hH'T hH'
      obtain ⟨hfacts, hcl⟩ := (htModels_append H' T _ _).mp hH'
      have hHH' : ∀ x ∈ H, x ∈ H' := (htModels_factsOf H' T H).mp hfacts
      by_cases hcase : ∃ c ∈ T.filter (fun y => decide (y ∉ H)), c ∈ H'
      · obtain ⟨c, hc, hcH'⟩ := hcase
        refine .inl fun x hx => ?_
        by_cases hxH : x ∈ H
        · exact hHH' x hxH
        · exact (htModels_clique H' T _ hDT).mp hcl c hc hcH' x ((hDmem x).mpr ⟨hx, hxH⟩)
      · refine .inr fun x hx => ?_
        by_cases hxH : x ∈ H
        · exact hxH
        · exact absurd ⟨x, (hDmem x).mpr ⟨hH'T x hx, hxH⟩, hx⟩ hcase
    -- `T` is in equilibrium for `Δ ++ Ctx`
    have hEΔ : IsEquilibrium (Δ ++ Ctx) T := by
      refine ⟨(htModels_append T T _ _).mpr ⟨hTΔ, hCtxT⟩, fun H' hH'T hH' => ?_⟩
      obtain ⟨hH'Δ, hH'Ctx⟩ := (htModels_append H' T _ _).mp hH'
      rcases hsplit H' hH'T hH'Ctx with h | h
      · exact h
      · have hHH' : ∀ x ∈ H, x ∈ H' :=
          (htModels_factsOf H' T H).mp ((htModels_append H' T _ _).mp hH'Ctx).1
        exact absurd (htModels_congr (fun x => ⟨fun hx => h x hx, fun hx => hHH' x hx⟩) hH'Δ) hΔ
    -- …but not for `Γ ++ Ctx`, because `H` is a strictly smaller HT model
    have hEΓ : ¬ IsEquilibrium (Γ ++ Ctx) T := by
      rintro ⟨_, hMin⟩
      exact hne (hMin H hHT ((htModels_append H T _ _).mpr ⟨hΓ, hCtxH⟩))
    exact hEΓ ((hSE Ctx T).mpr hEΔ)
  · -- `T` is not even a classical model of `Δ`: the facts of `T` suffice
    have hEΓ : IsEquilibrium (Γ ++ factsOf T) T := by
      refine ⟨(htModels_append T T _ _).mpr
        ⟨htModels_total hHT hΓ, (htModels_factsOf T T T).mpr fun _ hx => hx⟩, ?_⟩
      intro H' _ hH'
      exact (htModels_factsOf H' T T).mp ((htModels_append H' T _ _).mp hH').2
    have hEΔ := (hSE (factsOf T) T).mp hEΓ
    exact hTΔ ((htModels_append T T _ _).mp hEΔ.1).1

/-! ## The theorem. -/

theorem stronglyEquiv_iff_htEquiv (Γ Δ : List (Formula α)) :
    StronglyEquiv Γ Δ ↔ HTEquiv Γ Δ := by
  refine ⟨fun hSE H T hHT => ?_, htEquiv_stronglyEquiv⟩
  constructor
  · intro hΓ
    by_cases hΔ : HTModels H T Δ
    · exact hΔ
    · exact absurd hSE (not_stronglyEquiv_of_ht hHT hΓ hΔ)
  · intro hΔ
    by_cases hΓ : HTModels H T Γ
    · exact hΓ
    · exact absurd (fun Ctx T => (hSE Ctx T).symm)
        (not_stronglyEquiv_of_ht hHT hΔ hΓ)

/-! ## SE-models, and deciding strong equivalence of programs.

For a normal program the HT models are the *SE-models*: pairs `H ⊆ T` with
`T` a classical model of `P` and `H` a model of the reduct `P^T`. Since both
conditions only look at the atoms `P` mentions, checking them over a finite
universe decides strong equivalence. -/

/-- `(H, T)` is an SE-model of `P`. -/
def IsSEModel (P : Program α) (H T : Interp α) : Prop :=
  Models P T ∧ Models (reduct P T) H

instance (P : Program α) (H T : Interp α) : Decidable (IsSEModel P H T) := by
  unfold IsSEModel; exact inferInstance

/-- Strong equivalence of normal programs is equality of SE-models. -/
theorem stronglyEquiv_programs_iff (P Q : Program α) :
    StronglyEquiv P.toFormulas Q.toFormulas ↔
      ∀ H T : Interp α, (∀ x ∈ H, x ∈ T) → (IsSEModel P H T ↔ IsSEModel Q H T) := by
  rw [stronglyEquiv_iff_htEquiv]
  constructor <;> intro h H T hHT
  · have h' := h H T hHT
    rw [htModels_toFormulas, htModels_toFormulas] at h'
    constructor
    · rintro ⟨hM, hR⟩
      obtain ⟨a, b⟩ := h'.mp ⟨hR, hM⟩
      exact ⟨b, a⟩
    · rintro ⟨hM, hR⟩
      obtain ⟨a, b⟩ := h'.mpr ⟨hR, hM⟩
      exact ⟨b, a⟩
  · have h' := h H T hHT
    rw [htModels_toFormulas, htModels_toFormulas]
    constructor
    · rintro ⟨hR, hM⟩
      obtain ⟨a, b⟩ := h'.mp ⟨hM, hR⟩
      exact ⟨b, a⟩
    · rintro ⟨hR, hM⟩
      obtain ⟨a, b⟩ := h'.mpr ⟨hM, hR⟩
      exact ⟨b, a⟩

/-! ### Only the program's own atoms matter. -/

omit [DecidableEq α] in
theorem models_congr_atoms {P : Program α} {T T' : Interp α}
    (h : ∀ x ∈ P.atoms, (x ∈ T ↔ x ∈ T')) : Models P T ↔ Models P T' := by
  have key : ∀ (X Y : Interp α), (∀ x ∈ P.atoms, (x ∈ X ↔ x ∈ Y)) →
      Models P X → Models P Y := by
    intro X Y hXY hM r hr hf
    refine (hXY r.head (mem_atoms_of_head P hr)).mp (hM r hr ⟨fun p hp => ?_, fun n hn => ?_⟩)
    · exact (hXY p (mem_atoms_of_mem_pos hr hp)).mpr (hf.1 p hp)
    · exact fun hnX => hf.2 n hn ((hXY n (mem_atoms_of_mem_neg hr hn)).mp hnX)
  exact ⟨key T T' h, key T' T fun x hx => (h x hx).symm⟩

theorem reduct_congr_atoms (P : Program α) {T T' : Interp α}
    (h : ∀ x ∈ P.atoms, (x ∈ T ↔ x ∈ T')) : reduct P T = reduct P T' := by
  unfold reduct
  congr 1
  apply List.filter_congr
  intro r hr
  apply decide_eq_decide.mpr
  constructor
  · exact fun hT n hn hnT' => hT n hn ((h n (mem_atoms_of_mem_neg hr hn)).mpr hnT')
  · exact fun hT' n hn hnT => hT' n hn ((h n (mem_atoms_of_mem_neg hr hn)).mp hnT)

theorem isSEModel_congr {P : Program α} {H H' T T' : Interp α}
    (hT : ∀ x ∈ P.atoms, (x ∈ T ↔ x ∈ T')) (hH : ∀ x ∈ P.atoms, (x ∈ H ↔ x ∈ H'))
    (hSE : IsSEModel P H T) : IsSEModel P H' T' := by
  obtain ⟨hM, hR⟩ := hSE
  refine ⟨(models_congr_atoms hT).mp hM, ?_⟩
  rw [← reduct_congr_atoms P hT]
  refine (models_congr_atoms (P := reduct P T) ?_).mp hR
  intro x hx
  exact hH x (atoms_reduct_subset P T hx)

/-- Decide strong equivalence over a universe `A` of atoms. -/
def seEquivOn (P Q : Program α) (A : List α) : Bool :=
  (List.allSubsets A).all fun T =>
    (List.allSubsets T).all fun H => decide (IsSEModel P H T ↔ IsSEModel Q H T)

/-- **Deciding strong equivalence.** Over a universe containing the atoms of
    both programs, checking the SE-models decides it. -/
theorem stronglyEquiv_of_seEquivOn {P Q : Program α} {A : List α}
    (hP : ∀ x ∈ P.atoms, x ∈ A) (hQ : ∀ x ∈ Q.atoms, x ∈ A)
    (h : seEquivOn P Q A = true) : StronglyEquiv P.toFormulas Q.toFormulas := by
  rw [stronglyEquiv_programs_iff]
  intro H T hHT
  rw [seEquivOn, List.all_eq_true] at h
  -- restrict both worlds to `A`, then move to enumerated representatives
  have hTA : ∀ x ∈ T.filter (fun y => decide (y ∈ A)), x ∈ A :=
    fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  obtain ⟨T', hT'mem, hT'eq⟩ := exists_mem_allSubsets A _ hTA
  obtain ⟨hT'₁, hT'₂⟩ := (equiv_iff _ T').mp hT'eq
  have hHT' : ∀ x ∈ H.filter (fun y => decide (y ∈ A)), x ∈ T' := by
    intro x hx
    obtain ⟨hxH, hxA⟩ := List.mem_filter.mp hx
    exact hT'₁ x (List.mem_filter.mpr ⟨hHT x hxH, hxA⟩)
  obtain ⟨H', hH'mem, hH'eq⟩ := exists_mem_allSubsets T' _ hHT'
  obtain ⟨hH'₁, hH'₂⟩ := (equiv_iff _ H').mp hH'eq
  have hcore := of_decide_eq_true
    ((List.all_eq_true.mp (h T' hT'mem)) H' hH'mem)
  -- the two worlds agree with their representatives on every relevant atom
  have hTagree : ∀ (R : Program α), (∀ x ∈ R.atoms, x ∈ A) →
      ∀ x ∈ R.atoms, (x ∈ T ↔ x ∈ T') := by
    intro R hR x hx
    constructor
    · exact fun hxT => hT'₁ x (List.mem_filter.mpr ⟨hxT, decide_eq_true (hR x hx)⟩)
    · exact fun hxT' => (List.mem_filter.mp (hT'₂ x hxT')).1
  have hHagree : ∀ (R : Program α), (∀ x ∈ R.atoms, x ∈ A) →
      ∀ x ∈ R.atoms, (x ∈ H ↔ x ∈ H') := by
    intro R hR x hx
    constructor
    · exact fun hxH => hH'₁ x (List.mem_filter.mpr ⟨hxH, decide_eq_true (hR x hx)⟩)
    · exact fun hxH' => (List.mem_filter.mp (hH'₂ x hxH')).1
  constructor
  · intro hSE
    refine isSEModel_congr (fun x hx => ((hTagree Q hQ) x hx).symm)
      (fun x hx => ((hHagree Q hQ) x hx).symm) (hcore.mp ?_)
    exact isSEModel_congr (hTagree P hP) (hHagree P hP) hSE
  · intro hSE
    refine isSEModel_congr (fun x hx => ((hTagree P hP) x hx).symm)
      (fun x hx => ((hHagree P hP) x hx).symm) (hcore.mpr ?_)
    exact isSEModel_congr (hTagree Q hQ) (hHagree Q hQ) hSE

/-! ## Examples.

`p ← q.` and `q ← p.` have the same answer sets — only `∅` — and are the
standard example of programs that must not be interchanged: adding the fact
`q.` gives `{p, q}` on one side and `{q}` on the other. The HT model
`({}, {p})` is what detects this. -/

/-- The formula theory that derives p from q. -/
def pFromQ : List (Formula String) := [Formula.imp (Formula.atom "q") (Formula.atom "p")]
/-- The formula theory that derives q from p. -/
def qFromP : List (Formula String) := [Formula.imp (Formula.atom "p") (Formula.atom "q")]

-- ordinary equivalence: both have `∅` as their only equilibrium model

/-- …but they are not strongly equivalent, and `({}, {p})` is the witness. -/
example : ¬ StronglyEquiv pFromQ qFromP :=
  not_stronglyEquiv_of_ht (H := []) (T := ["p"]) (by decide) (by decide) (by decide)

/-! ### The same, as programs. -/

/-- The normal program that derives p from q. -/
def pq : Program String := [{ head := "p", pos := ["q"] }]
/-- The normal program that derives q from p. -/
def qp : Program String := [{ head := "q", pos := ["p"] }]
/-- The program that derives each of p and q from the other. -/
def cyc : Program String := [{ head := "p", pos := ["q"] }, { head := "q", pos := ["p"] }]

-- same answer sets, different SE-models

/-- `pq` with the tautological rule `p ← p` added. -/
def pqTaut : Program String := pq ++ [{ head := "p", pos := ["p"] }]

-- a tautological rule changes nothing, in any context

example : StronglyEquiv pq.toFormulas pqTaut.toFormulas :=
  stronglyEquiv_of_seEquivOn (A := ["p", "q"]) (by decide) (by decide) (by decide)

/-- Adding a tautology is always safe. -/
example (p : String) :
    StronglyEquiv [Formula.atom p]
      [Formula.atom p, Formula.imp (Formula.atom p) (Formula.atom p)] := by
  refine htEquiv_stronglyEquiv fun H T _ => ⟨fun h φ hφ => ?_, fun h φ hφ => ?_⟩
  · rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact h _ (List.mem_cons_self)
    · rcases List.mem_singleton.mp hφ' with rfl
      exact (htEval_imp H T _ _).mpr ⟨id, id⟩
  · exact h φ (List.mem_cons.mpr (.inl (List.mem_singleton.mp hφ)))

end LeanASP
