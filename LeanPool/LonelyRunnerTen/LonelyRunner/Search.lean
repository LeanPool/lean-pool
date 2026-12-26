/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Powerset

/-!
# T3  Search soundness

Abstract set cover: classes `x : X`, times `t : T`, `A x : Finset T`.  All times must be covered.

## (a) Scheme lemma — `Run.sound_complete`

A node is `(S, R)` (selected, available); `InE A K S R C` says `C ∈ E(ν)`:
`C` is a minimal cover, `S ⊆ C`, `C \ S ⊆ R`, `|C| ≤ K`.

The search scheme is the inductive predicate `Run A K S R out` (a finite derivation = a terminating
run of the procedure at the node `(S, R)` with output list `out`).  Its rules:

* `prune`  : return nothing, allowed only if `E(ν) = ∅`                              [rule (i)]
* `delete` : shrink `R` to `R'`, allowed only if no member of `E(ν)` uses a deleted class
             outside `S`                                                              [rule (ii)]
* `emit` / `skip` : if `S` covers, emit `S` iff `S` is minimal **and `|S| ≤ K`**      [rule (iii),
  leaf]
* `split x` : for `x ∈ R \ S`, run the child `(S ∪ {x}, R \ {x})` and then the remainder
             `(S, R \ {x})`                                                           [rule (iii),
             branch]

**Ordering convention.**  The brief's n-ary branching on an uncovered `u` with candidates
`x₁, …, x_m` (the classes of `R` containing `u`, in the fixed order) is the composite
`split x₁ (child₁) (split x₂ (child₂) (… (split x_m (child_m) prune)))`: the child for `x_j` gets
`R \ {x₁, …, x_j}`, i.e. `R` minus the *candidates* up to and including `x_j`; after the last
candidate the remainder `(S, R \ {x₁..x_m})` has no class covering `u`, so its `E` is empty
(`prune`).  With this convention the children's `E`-sets partition `E(ν)` (`inE_insert_iff`,
`inE_erase_iff`), and `Run.sound_complete` says the output lists every member of `E(root)` exactly
once.

Three points where the brief's wording had to be tightened (tiny counterexamples in
`audit/t3_counterexamples.py` and the README):
1. the leaf must check `|S| ≤ K` (or pruning on "no slots left" must be mandatory);
2. "the classes before `x`" must mean the *candidates* before `x`, not all earlier classes of `R`;
3. rule (ii)/(E) is only correct for classes outside `S`; here this is automatic because `delete`
   speaks about `C \ S` and `split` removes `x` from `R`.

## (b) Weighted gain bound — `bound_B`, `bound_E`, `prune_B`, `prune_E`

`gain A w U x = Σ_{t ∈ U ∩ A x} w t`.  `IsTop f R s b` says `b` bounds the sum of `f` over every
subset of `R` with at most `s` elements; the sum of the `s` largest values is such a `b`
(`TopSum.lean`).  `prune_B` is an instance of rule (i) and `prune_E` of rule (ii), for any weights.

## (c) Symmetry — `orbit_representatives_complete`

A group `G` acts on `X` and `T` with `g • t ∈ A (g • x) ↔ t ∈ A x`.  If the visited family `Vis` of
partial selections contains `∅` and, for each visited non-covering `S` with a free slot, some
uncovered `u` such that every extension `S ∪ {x}` (`u ∈ A x`) has a `G`-translate in `Vis`, then
every minimal cover of size `≤ K` has a `G`-translate in `Vis`.

WARNING (needs an extra hypothesis if combined with (a)): orbit pruning is **not** sound together
with the sibling exclusion of `split` unless the representative that is kept is explored with an
available set containing the translate of the pruned node's available set.  Example:
`A a = {1,2}`, `A b = {1,3}`, `G` swapping `a ↔ b`, `2 ↔ 3`; branching on `u = 1` with order
`a, b` gives children `({a}, R = {b})` and `({b}, R = ∅)`; keeping the second as the representative
of the orbit `{a} ~ {b}` loses the only minimal cover `{a, b}`.  The theorem below is therefore
stated for selections `S` alone (all classes available).
-/

@[expose] public section

namespace LonelyRunner.Search

variable {X T : Type*} [DecidableEq X]

/-- `C` covers every time. -/
def IsCover (A : X → Finset T) (C : Finset X) : Prop := ∀ t : T, ∃ x ∈ C, t ∈ A x

/-- Minimal cover: no proper subset covers. -/
def IsMinCover (A : X → Finset T) (C : Finset X) : Prop :=
  IsCover A C ∧ ∀ C' : Finset X, C' ⊂ C → ¬ IsCover A C'

/-- `C ∈ E(ν)` for the node `ν = (S, R)` with `K` slots in total. -/
def InE (A : X → Finset T) (K : ℕ) (S R C : Finset X) : Prop :=
  IsMinCover A C ∧ S ⊆ C ∧ C \ S ⊆ R ∧ C.card ≤ K

omit [DecidableEq X] in
theorem IsCover.mono {A : X → Finset T} {C C' : Finset X} (h : IsCover A C) (hsub : C ⊆ C') :
    IsCover A C' := by
  intro t
  obtain ⟨x, hx, ht⟩ := h t
  exact ⟨x, hsub hx, ht⟩

/-! ### (a) the scheme lemma -/

/-- If `S` already covers, the only possible member of `E(S, R)` is `S` itself. -/
theorem eq_of_inE_of_cover {A : X → Finset T} {K : ℕ} {S R C : Finset X}
    (hS : IsCover A S) (hC : InE A K S R C) : C = S := by
  by_contra hne
  have hss : S ⊂ C := Finset.ssubset_iff_subset_ne.mpr ⟨hC.2.1, fun h => hne h.symm⟩
  exact hC.1.2 S hss hS

/-- Members of `E` of the child `(S ∪ {x}, R \ {x})`: the members of `E(S, R)` containing `x`. -/
theorem inE_insert_iff {A : X → Finset T} {K : ℕ} {S R : Finset X} {x : X} (hx : x ∈ R)
    (C : Finset X) :
    InE A K (insert x S) (R.erase x) C ↔ InE A K S R C ∧ x ∈ C := by
  constructor
  · rintro ⟨hmin, hS, hR, hK⟩
    have hxC : x ∈ C := hS (Finset.mem_insert_self x S)
    refine ⟨⟨hmin, (Finset.subset_insert x S).trans hS, ?_, hK⟩, hxC⟩
    intro y hy
    rw [Finset.mem_sdiff] at hy
    by_cases hyx : y = x
    · rw [hyx]; exact hx
    · have hy' : y ∈ C \ insert x S := by
        rw [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨hy.1, fun h => h.elim hyx hy.2⟩
      exact Finset.mem_of_mem_erase (hR hy')
  · rintro ⟨⟨hmin, hS, hR, hK⟩, hxC⟩
    refine ⟨hmin, Finset.insert_subset hxC hS, ?_, hK⟩
    intro y hy
    rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hy
    exact Finset.mem_erase.mpr ⟨hy.2.1, hR (Finset.mem_sdiff.mpr ⟨hy.1, hy.2.2⟩)⟩

/-- Members of `E` of the remainder `(S, R \ {x})`: the members of `E(S, R)` not containing `x`. -/
theorem inE_erase_iff {A : X → Finset T} {K : ℕ} {S R : Finset X} {x : X} (hxS : x ∉ S)
    (C : Finset X) :
    InE A K S (R.erase x) C ↔ InE A K S R C ∧ x ∉ C := by
  constructor
  · rintro ⟨hmin, hS, hR, hK⟩
    refine ⟨⟨hmin, hS, fun y hy => Finset.mem_of_mem_erase (hR hy), hK⟩, fun hxC => ?_⟩
    have h := hR (Finset.mem_sdiff.mpr ⟨hxC, hxS⟩)
    exact (Finset.mem_erase.mp h).1 rfl
  · rintro ⟨⟨hmin, hS, hR, hK⟩, hxC⟩
    refine ⟨hmin, hS, fun y hy => Finset.mem_erase.mpr ⟨?_, hR hy⟩, hK⟩
    intro hyx
    rw [hyx] at hy
    exact hxC (Finset.mem_sdiff.mp hy).1

/-- The search scheme (see the module docstring). -/
inductive Run (A : X → Finset T) (K : ℕ) : Finset X → Finset X → List (Finset X) → Prop
  | prune {S R : Finset X} (h : ∀ C, ¬ InE A K S R C) : Run A K S R []
  | delete {S R R' : Finset X} {out : List (Finset X)} (hsub : R' ⊆ R)
      (h : ∀ C, InE A K S R C → C \ S ⊆ R') (hrun : Run A K S R' out) : Run A K S R out
  | emit {S R : Finset X} (hmin : IsMinCover A S) (hK : S.card ≤ K) : Run A K S R [S]
  | skip {S R : Finset X} (hcov : IsCover A S) (hno : ¬ (IsMinCover A S ∧ S.card ≤ K)) :
      Run A K S R []
  | split {S R : Finset X} {out₁ out₂ : List (Finset X)} (x : X) (hx : x ∈ R) (hxS : x ∉ S)
      (h₁ : Run A K (insert x S) (R.erase x) out₁) (h₂ : Run A K S (R.erase x) out₂) :
      Run A K S R (out₁ ++ out₂)

/-- **Scheme lemma (T3a).**  Any run of the scheme at the node `(S, R)` outputs every member of
`E(S, R)` exactly once, and nothing else. -/
theorem Run.sound_complete {A : X → Finset T} {K : ℕ} {S R : Finset X} {out : List (Finset X)}
    (h : Run A K S R out) : out.Nodup ∧ ∀ C, C ∈ out ↔ InE A K S R C := by
  induction h with
  | prune h =>
    exact ⟨List.nodup_nil, fun C => ⟨fun hC => by simp at hC, fun hC => absurd hC (h C)⟩⟩
  | delete hsub h _ ih =>
    refine ⟨ih.1, fun C => (ih.2 C).trans ⟨?_, ?_⟩⟩
    · rintro ⟨hmin, hS, hR, hK⟩
      exact ⟨hmin, hS, hR.trans hsub, hK⟩
    · intro hC
      exact ⟨hC.1, hC.2.1, h C hC, hC.2.2.2⟩
  | emit hmin hK =>
    refine ⟨List.nodup_singleton _, fun C => ?_⟩
    rw [List.mem_singleton]
    constructor
    · intro hCS
      rw [hCS]
      exact ⟨hmin, Finset.Subset.refl _, by simp, hK⟩
    · intro hC
      exact eq_of_inE_of_cover hmin.1 hC
  | skip hcov hno =>
    refine ⟨List.nodup_nil, fun C => ⟨fun hC => by simp at hC, fun hC => ?_⟩⟩
    have hCS := eq_of_inE_of_cover hcov hC
    rw [hCS] at hC
    exact absurd ⟨hC.1, hC.2.2.2⟩ hno
  | split x hx hxS _ _ ih₁ ih₂ =>
    refine ⟨List.Nodup.append ih₁.1 ih₂.1 ?_, fun C => ?_⟩
    · intro C h1 h2
      exact ((inE_erase_iff hxS C).mp ((ih₂.2 C).mp h2)).2
        ((inE_insert_iff hx C).mp ((ih₁.2 C).mp h1)).2
    · rw [List.mem_append, ih₁.2 C, ih₂.2 C, inE_insert_iff hx C, inE_erase_iff hxS C]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h
        by_cases hxC : x ∈ C
        · exact Or.inl ⟨h, hxC⟩
        · exact Or.inr ⟨h, hxC⟩

/-- The "no candidate left" step that closes the brief's n-ary branching: if no available class
covers the uncovered time `u`, then `E(S, R) = ∅`. -/
theorem no_candidate {A : X → Finset T} {K : ℕ} {S R : Finset X} (u : T)
    (huS : ∀ x ∈ S, u ∉ A x) (huR : ∀ x ∈ R, u ∉ A x) : ∀ C, ¬ InE A K S R C := by
  intro C hC
  obtain ⟨x, hxC, hux⟩ := hC.1.1 u
  by_cases hxS : x ∈ S
  · exact huS x hxS hux
  · exact huR x (hC.2.2.1 (Finset.mem_sdiff.mpr ⟨hxC, hxS⟩)) hux

/-- "No slot left" pruning: if `S` does not cover and `|S| ≥ K`, then `E(S, R) = ∅`. -/
theorem no_slot {A : X → Finset T} {K : ℕ} {S R : Finset X} (hnc : ¬ IsCover A S)
    (hK : K ≤ S.card) : ∀ C, ¬ InE A K S R C := by
  intro C hC
  have hCS : C = S := (Finset.eq_of_subset_of_card_le hC.2.1 (hC.2.2.2.trans hK)).symm
  rw [hCS] at hC
  exact hnc hC.1.1

/-! ### (b) the weighted gain bound -/

section Gain

variable [DecidableEq T]

/-- `g_w(x) = Σ_{t ∈ U ∩ A x} w t`. -/
def gain (A : X → Finset T) (w : T → ℕ) (U : Finset T) (x : X) : ℕ :=
  ∑ t ∈ U.filter (fun t => t ∈ A x), w t

/-- `b` bounds the sum of `f` over every subset of `R` with at most `s` elements.  The sum of the
`s` largest values of `f` on `R` has this property (`isTop_topSum`) and is the least such `b`. -/
def IsTop (f : X → ℕ) (R : Finset X) (s b : ℕ) : Prop :=
  ∀ Y : Finset X, Y ⊆ R → Y.card ≤ s → ∑ y ∈ Y, f y ≤ b

omit [DecidableEq X] in
/-- If `Y` covers `U`, the total weight of `U` is at most the total gain of `Y`. -/
theorem weight_le_sum_gain (A : X → Finset T) (w : T → ℕ) (U : Finset T) (Y : Finset X)
    (hcov : ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x) :
    ∑ t ∈ U, w t ≤ ∑ x ∈ Y, gain A w U x := by
  have hswap : ∑ x ∈ Y, gain A w U x = ∑ t ∈ U, ∑ x ∈ Y, (if t ∈ A x then w t else 0) := by
    unfold gain
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  apply Finset.sum_le_sum
  intro t ht
  obtain ⟨x, hx, htx⟩ := hcov t ht
  calc w t = (if t ∈ A x then w t else 0) := by rw [ite_eq_left htx]
    _ ≤ ∑ x ∈ Y, (if t ∈ A x then w t else 0) :=
        Finset.single_le_sum (f := fun x => if t ∈ A x then w t else 0)
          (fun _ _ => Nat.zero_le _) hx

omit [DecidableEq X] in
/-- **(B)**: `w(U) ≤ Top_s`. -/
theorem bound_B (A : X → Finset T) (w : T → ℕ) (U : Finset T) (Y R : Finset X) (s b : ℕ)
    (hY : Y ⊆ R) (hcard : Y.card ≤ s) (hcov : ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x)
    (htop : IsTop (gain A w U) R s b) : ∑ t ∈ U, w t ≤ b :=
  (weight_le_sum_gain A w U Y hcov).trans (htop Y hY hcard)

omit [DecidableEq X] in
/-- **(E)**: every `x ∈ X'` satisfies `g_w(x) + Top_{s-1}(R) ≥ w(U)` (Top over all of `R`). -/
theorem bound_E (A : X → Finset T) (w : T → ℕ) (U : Finset T) (Y R : Finset X) (s b : ℕ) (x : X)
    (hY : Y ⊆ R) (hcard : Y.card ≤ s) (hcov : ∀ t ∈ U, ∃ x ∈ Y, t ∈ A x) (hx : x ∈ Y)
    (htop : IsTop (gain A w U) R (s - 1) b) : ∑ t ∈ U, w t ≤ gain A w U x + b := by
  classical
  have h1 := weight_le_sum_gain A w U Y hcov
  have h2 : gain A w U x + ∑ y ∈ Y.erase x, gain A w U y = ∑ y ∈ Y, gain A w U y :=
    Finset.add_sum_erase Y (gain A w U) hx
  have hc : (Y.erase x).card ≤ s - 1 := by
    rw [Finset.card_erase_of_mem hx]; omega
  have h3 := htop (Y.erase x) ((Finset.erase_subset x Y).trans hY) hc
  omega

variable [Fintype T]

/-- The uncovered times of a partial selection. -/
def uncov (A : X → Finset T) (S : Finset X) : Finset T :=
  Finset.univ.filter (fun t => ∀ x ∈ S, t ∉ A x)

theorem cover_of_inE {A : X → Finset T} {K : ℕ} {S R C : Finset X} (hC : InE A K S R C) :
    ∀ t ∈ uncov A S, ∃ x ∈ C \ S, t ∈ A x := by
  intro t ht
  obtain ⟨x, hxC, htx⟩ := hC.1.1 t
  refine ⟨x, Finset.mem_sdiff.mpr ⟨hxC, fun hxS => ?_⟩, htx⟩
  exact (Finset.mem_filter.mp ht).2 x hxS htx

theorem card_sdiff_le_slots {K : ℕ} {S C : Finset X} (hS : S ⊆ C) (hK : C.card ≤ K) :
    (C \ S).card ≤ K - S.card := by
  have h := Finset.card_sdiff_add_card_eq_card hS
  omega

/-- If (B) fails at a node, `E(ν) = ∅`: rule (i) applies. -/
theorem prune_B {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card) b)
    (hfail : b < ∑ t ∈ uncov A S, w t) : ∀ C, ¬ InE A K S R C := by
  intro C hC
  have h := bound_B A w (uncov A S) (C \ S) R (K - S.card) b hC.2.2.1
    (card_sdiff_le_slots hC.2.1 hC.2.2.2) (cover_of_inE hC) htop
  omega

/-- If (E) fails for `x`, no member of `E(ν)` uses `x` outside `S`: rule (ii) applies to `x`. -/
theorem prune_E {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (x : X) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card - 1) b)
    (hfail : gain A w (uncov A S) x + b < ∑ t ∈ uncov A S, w t) :
    ∀ C, InE A K S R C → C \ S ⊆ R.erase x := by
  intro C hC y hy
  refine Finset.mem_erase.mpr ⟨?_, hC.2.2.1 hy⟩
  intro hyx
  rw [hyx] at hy
  have h := bound_E A w (uncov A S) (C \ S) R (K - S.card) b x hC.2.2.1
    (card_sdiff_le_slots hC.2.1 hC.2.2.2) (cover_of_inE hC) hy htop
  omega

/-- The search with the weighted pruning, for any choice of weights at each node, still satisfies
the scheme: `prune_B` feeds `Run.prune` and `prune_E` feeds `Run.delete`. -/
theorem Run.of_prune_B {A : X → Finset T} {K : ℕ} {S R : Finset X} (w : T → ℕ) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card) b)
    (hfail : b < ∑ t ∈ uncov A S, w t) : Run A K S R [] :=
  Run.prune (prune_B w b htop hfail)

theorem Run.of_prune_E {A : X → Finset T} {K : ℕ} {S R : Finset X} {out : List (Finset X)}
    (w : T → ℕ) (x : X) (b : ℕ)
    (htop : IsTop (gain A w (uncov A S)) R (K - S.card - 1) b)
    (hfail : gain A w (uncov A S) x + b < ∑ t ∈ uncov A S, w t)
    (hrun : Run A K S (R.erase x) out) : Run A K S R out :=
  Run.delete (Finset.erase_subset x R) (prune_E w x b htop hfail) hrun

end Gain

/-! ### (c) symmetry -/

section Symmetry

variable {G : Type*} [Group G] [MulAction G X] [MulAction G T]

/-- The translate `g • C` of a selection. -/
def act (g : G) (C : Finset X) : Finset X := C.image (fun y => g • y)

theorem mem_act {g : G} {C : Finset X} {y : X} : y ∈ act g C ↔ g⁻¹ • y ∈ C := by
  unfold act
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rw [← hxy, inv_smul_smul]
    exact hx
  · intro h
    exact ⟨g⁻¹ • y, h, smul_inv_smul g y⟩

theorem smul_mem_act {g : G} {C : Finset X} {x : X} : g • x ∈ act g C ↔ x ∈ C := by
  rw [mem_act, inv_smul_smul]

theorem act_mul (g' g : G) (C : Finset X) : act g' (act g C) = act (g' * g) C := by
  ext y
  simp only [mem_act, mul_inv_rev, mul_smul]

theorem card_act (g : G) (C : Finset X) : (act g C).card = C.card :=
  Finset.card_image_of_injective C (MulAction.injective g)

theorem act_subset {g : G} {C D : Finset X} (h : C ⊆ D) : act g C ⊆ act g D :=
  Finset.image_subset_image h

/-- Minimality in terms of single deletions. -/
theorem isMinCover_iff_erase {A : X → Finset T} {C : Finset X} :
    IsMinCover A C ↔ IsCover A C ∧ ∀ x ∈ C, ¬ IsCover A (C.erase x) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x hx => h2 _ (Finset.erase_ssubset hx)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun C' hC' hcov => ?_⟩
    obtain ⟨x, hxC, hxC'⟩ := Finset.exists_of_ssubset hC'
    exact h2 x hxC (hcov.mono (Finset.subset_erase.mpr ⟨hC'.1, hxC'⟩))

theorem isCover_act {A : X → Finset T}
    (hA : ∀ (g : G) (x : X) (t : T), g • t ∈ A (g • x) ↔ t ∈ A x)
    {C : Finset X} (hC : IsCover A C) (g : G) : IsCover A (act g C) := by
  intro t
  obtain ⟨x, hx, ht⟩ := hC (g⁻¹ • t)
  refine ⟨g • x, smul_mem_act.mpr hx, ?_⟩
  have h := (hA g x (g⁻¹ • t)).mpr ht
  rw [smul_inv_smul] at h
  exact h

/-- Translates of minimal covers are minimal covers. -/
theorem isMinCover_act {A : X → Finset T}
    (hA : ∀ (g : G) (x : X) (t : T), g • t ∈ A (g • x) ↔ t ∈ A x)
    {C : Finset X} (hC : IsMinCover A C) (g : G) : IsMinCover A (act g C) := by
  rw [isMinCover_iff_erase] at hC ⊢
  refine ⟨isCover_act hA hC.1 g, fun y hy hcov => ?_⟩
  have hx : g⁻¹ • y ∈ C := mem_act.mp hy
  apply hC.2 (g⁻¹ • y) hx
  intro t
  obtain ⟨z, hz, htz⟩ := hcov (g • t)
  obtain ⟨hzy, hzC⟩ := Finset.mem_erase.mp hz
  refine ⟨g⁻¹ • z, Finset.mem_erase.mpr ⟨fun h => hzy (MulAction.injective g⁻¹ h),
    mem_act.mp hzC⟩, ?_⟩
  have h := hA g (g⁻¹ • z) t
  rw [smul_inv_smul] at h
  exact h.mp htz

/-- **Symmetry (T3c).**  Exploring one representative per `G`-orbit of partial selections reaches a
member of every `G`-orbit of minimal covers of size `≤ K`. -/
theorem orbit_representatives_complete {A : X → Finset T}
    (hA : ∀ (g : G) (x : X) (t : T), g • t ∈ A (g • x) ↔ t ∈ A x) (K : ℕ)
    (Vis : Set (Finset X)) (hroot : (∅ : Finset X) ∈ Vis)
    (hstep : ∀ S ∈ Vis, ¬ IsCover A S → S.card < K →
      ∃ u : T, (∀ x ∈ S, u ∉ A x) ∧
        ∀ x : X, u ∈ A x → ∃ g : G, act g (insert x S) ∈ Vis)
    (C : Finset X) (hC : IsMinCover A C) (hCK : C.card ≤ K) :
    ∃ g : G, act g C ∈ Vis := by
  have key : ∀ k, k ≤ C.card → ∃ g : G, ∃ S ∈ Vis, S ⊆ act g C ∧ S.card = k := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨1, ∅, hroot, Finset.empty_subset _, Finset.card_empty⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, S, hSV, hSsub, hScard⟩ := ih (by omega)
      have hmin := isMinCover_act hA hC g
      have hcardC : (act g C).card = C.card := card_act g C
      have hne : S ≠ act g C := by
        intro h
        rw [h, hcardC] at hScard
        omega
      have hnc : ¬ IsCover A S :=
        hmin.2 S (Finset.ssubset_iff_subset_ne.mpr ⟨hSsub, hne⟩)
      obtain ⟨u, hu, hext⟩ := hstep S hSV hnc (by omega)
      obtain ⟨x, hxC, hux⟩ := hmin.1 u
      have hxS : x ∉ S := fun h => hu x h hux
      obtain ⟨g', hg'⟩ := hext x hux
      refine ⟨g' * g, act g' (insert x S), hg', ?_, ?_⟩
      · rw [← act_mul]
        exact act_subset (Finset.insert_subset hxC hSsub)
      · rw [card_act, Finset.card_insert_eq_ite, ite_eq_right hxS, hScard]
  obtain ⟨g, S, hSV, hSsub, hScard⟩ := key C.card le_rfl
  have hSeq : S = act g C :=
    Finset.eq_of_subset_of_card_le hSsub (le_of_eq (by rw [card_act, hScard]))
  rw [hSeq] at hSV
  exact ⟨g, hSV⟩

end Symmetry

end LonelyRunner.Search
