/-
Copyright (c) 2026 Nelson Higuera Ruiz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nelson Higuera Ruiz
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.LeanASP.Theorems

/-!
# Renaming atoms, and interning them as `Nat`

`Interp String` compares atoms with string equality, which dominates the cost
of every membership test in `step`. Interning the atoms as `Nat` fixes that,
and it is sound because the stable-model semantics only ever inspects atoms
through equality: any renaming that is injective on the atoms of the program
transports stable models both ways.

* `Rule.mapAtoms`, `Program.mapAtoms` — renaming.
* `models_reduct_map` — models of the reduct transport.
* `stable_mapAtoms` — **stability is invariant under injective renaming**.
* `idx`, `Program.intern` — the interner: each atom becomes its index in the
  program's atom list, which is injective exactly where it must be.
-/

@[expose] public section

namespace LeanASP

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-! ## Renaming. -/

/-- Rename the atoms of a rule while preserving the roles of its literals. -/
def Rule.mapAtoms (f : α → β) (r : Rule α) : Rule β :=
  { head := f r.head, pos := r.pos.map f, neg := r.neg.map f }

/-- Rename the atoms in each rule of a program. -/
def Program.mapAtoms (f : α → β) (P : Program α) : Program β := P.map (Rule.mapAtoms f)

omit [DecidableEq α] [DecidableEq β] in
theorem mem_mapAtoms {f : α → β} {P : Program α} {r' : Rule β} :
    r' ∈ P.mapAtoms f ↔ ∃ r ∈ P, r' = r.mapAtoms f := by
  unfold Program.mapAtoms
  rw [List.mem_map]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩⟩

/-- Models of the reduct transport along a renaming injective on `atoms(P)`. -/
theorem models_reduct_map {f : α → β} {P : Program α} {I J : Interp α}
    (hinj : ∀ x ∈ P.atoms, ∀ y ∈ P.atoms, f x = f y → x = y)
    (hI : ∀ x ∈ I, x ∈ P.atoms) (hJ : ∀ x ∈ J, x ∈ P.atoms) :
    Models (reduct (P.mapAtoms f) (I.map f)) (J.map f) ↔ Models (reduct P I) J := by
  constructor
  · intro hM r' hr' hf'
    obtain ⟨r, hr, hneg, rfl⟩ := (mem_reduct_iff P I r').mp hr'
    have hmem : ({ r.mapAtoms f with neg := [] } : Rule β) ∈ reduct (P.mapAtoms f) (I.map f) := by
      refine (mem_reduct_iff _ _ _).mpr ⟨r.mapAtoms f, mem_mapAtoms.mpr ⟨r, hr, rfl⟩, ?_, rfl⟩
      intro n hn hnI
      rcases List.mem_map.mp hn with ⟨n', hn', rfl⟩
      rcases List.mem_map.mp hnI with ⟨y, hy, hfy⟩
      exact hneg n' hn'
        (hinj y (hI y hy) n' (mem_atoms_of_mem_neg hr hn') hfy ▸ hy)
    have hfires : ({ r.mapAtoms f with neg := [] } : Rule β).fires (J.map f) := by
      refine ⟨fun p hp => ?_, fun n hn => by cases hn⟩
      rcases List.mem_map.mp hp with ⟨p', hp', rfl⟩
      exact List.mem_map.mpr ⟨p', hf'.1 p' hp', rfl⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp (hM _ hmem hfires)
    exact hinj y (hJ y hy) r.head (mem_atoms_of_head P hr) hfy ▸ hy
  · intro hM r'' hr'' hf''
    obtain ⟨rf, hrf, hneg, rfl⟩ := (mem_reduct_iff _ _ r'').mp hr''
    obtain ⟨r, hr, rfl⟩ := mem_mapAtoms.mp hrf
    have hnegI : ∀ n ∈ r.neg, n ∉ I := by
      intro n hn hnI
      exact hneg (f n) (List.mem_map.mpr ⟨n, hn, rfl⟩) (List.mem_map.mpr ⟨n, hnI, rfl⟩)
    have hposJ : ∀ p ∈ r.pos, p ∈ J := by
      intro p hp
      obtain ⟨y, hy, hfy⟩ :=
        List.mem_map.mp (hf''.1 (f p) (List.mem_map.mpr ⟨p, hp, rfl⟩))
      exact hinj y (hJ y hy) p (mem_atoms_of_mem_pos hr hp) hfy ▸ hy
    have := hM { r with neg := [] } ((mem_reduct_iff P I _).mpr ⟨r, hr, hnegI, rfl⟩)
      ⟨hposJ, fun n hn => by cases hn⟩
    exact List.mem_map.mpr ⟨r.head, this, rfl⟩

/-- **Stability is invariant under renaming.** -/
theorem stable_mapAtoms {f : α → β} {P : Program α} {I : Interp α}
    (hinj : ∀ x ∈ P.atoms, ∀ y ∈ P.atoms, f x = f y → x = y)
    (hI : ∀ x ∈ I, x ∈ P.atoms) :
    IsStableModel (P.mapAtoms f) (I.map f) ↔ IsStableModel P I := by
  rw [stable_iff_minimal_reduct, stable_iff_minimal_reduct]
  constructor
  · rintro ⟨hM, hMin⟩
    refine ⟨(models_reduct_map hinj hI hI).mp hM, fun J hJ hMJ x hx => ?_⟩
    have hJA : ∀ y ∈ J, y ∈ P.atoms := fun y hy => hI y (hJ y hy)
    have hsub : ∀ z ∈ J.map f, z ∈ I.map f := by
      intro z hz
      rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩
      exact List.mem_map.mpr ⟨y, hJ y hy, rfl⟩
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp
      (hMin (J.map f) hsub ((models_reduct_map hinj hI hJA).mpr hMJ) (f x)
        (List.mem_map.mpr ⟨x, hx, rfl⟩))
    exact hinj y (hJA y hy) x (hI x hx) hfy ▸ hy
  · rintro ⟨hM, hMin⟩
    refine ⟨(models_reduct_map hinj hI hI).mpr hM, fun J' hJ' hMJ' z hz => ?_⟩
    -- pull `J'` back to the subset of `I` it names
    have hKsub : ∀ x ∈ I.filter (fun x => decide (f x ∈ J')), x ∈ I :=
      fun x hx => (List.mem_filter.mp hx).1
    have hKmap : ∀ w, w ∈ (I.filter (fun x => decide (f x ∈ J'))).map f ↔ w ∈ J' := by
      intro w
      constructor
      · intro hw
        rcases List.mem_map.mp hw with ⟨x, hx, rfl⟩
        exact of_decide_eq_true (List.mem_filter.mp hx).2
      · intro hw
        rcases List.mem_map.mp (hJ' w hw) with ⟨x, hx, rfl⟩
        exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true hw⟩, rfl⟩
    have hMK : Models (reduct P I) (I.filter (fun x => decide (f x ∈ J'))) :=
      (models_reduct_map hinj hI (fun x hx => hI x (hKsub x hx))).mp
        (models_congr (fun w => (hKmap w).symm) hMJ')
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact (hKmap (f x)).mp (List.mem_map.mpr
      ⟨x, hMin _ hKsub hMK x hx, rfl⟩)

/-! ## The interner. -/

/-- Position of `x` in `l`; `|l|` when absent. Injective on members of `l`. -/
def idx (l : List α) (x : α) : Nat :=
  match l with
  | [] => 0
  | a :: as => if x = a then 0 else 1 + idx as x

omit [DecidableEq β] in
theorem idx_inj : ∀ {l : List α} {x y : α}, x ∈ l → y ∈ l → idx l x = idx l y → x = y := by
  intro l
  induction l with
  | nil => intro _ _ hx _ _; cases hx
  | cons a as ih =>
      intro x y hx hy h
      by_cases hxa : x = a <;> by_cases hya : y = a
      · rw [hxa, hya]
      · exfalso; simp [idx, hxa, hya] at h; try omega
      · exfalso; simp [idx, hxa, hya] at h; try omega
      · refine ih ?_ ?_ (by simpa [idx, hxa, hya] using h)
        · rcases List.mem_cons.mp hx with rfl | h'; · exact absurd rfl hxa
          · exact h'
        · rcases List.mem_cons.mp hy with rfl | h'; · exact absurd rfl hya
          · exact h'

/-- Intern the atoms of `P` as their positions in `atoms(P)`. -/
def Program.intern (P : Program α) : Program Nat := P.mapAtoms (idx P.atoms.eraseDups)

/-- Interning is a renaming, so it preserves the stable models exactly. -/
theorem stable_intern {P : Program α} {I : Interp α} (hI : ∀ x ∈ I, x ∈ P.atoms) :
    IsStableModel P.intern (I.map (idx P.atoms.eraseDups)) ↔ IsStableModel P I :=
  stable_mapAtoms
    (fun _ hx _ hy h => idx_inj (mem_eraseDups.mpr hx) (mem_eraseDups.mpr hy) h) hI

/-! ## Interning in practice.

The interned program has the same answer sets, atom for atom, and every
membership test is a `Nat` comparison. -/

/-- A small named-atom program used to illustrate interning. -/
def internEx : Program String :=
  [ { head := "reachable_node_a" }
  , { head := "reachable_node_b", pos := ["reachable_node_a"] }
  , { head := "reachable_node_c", pos := ["reachable_node_b"], neg := ["blocked"] } ]

example : IsStableModel internEx.intern
    (["reachable_node_a", "reachable_node_b", "reachable_node_c"].map
      (idx internEx.atoms.eraseDups)) :=
  (stable_intern (by decide)).mpr (by decide)

end LeanASP
