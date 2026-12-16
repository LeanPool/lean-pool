/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ColumnWalkExcessAux

/-!
# Generic helpers for `offerBlockWalk_excess`: lists of walks and the telescoping of the wall gauges

Source: Part V, Section 9.3. Three pieces, none using any probability:

* `mapM_range_some`: a successful `Option` traversal of `List.range N` is the map of a function.
* `concatList_excess`: the excess of a concatenation of walks is the sum of the excesses.
* `telescope`: the bookkeeping identity behind the formula of `offerPrice`. For the crossings in the
columns
  `l, …, l + M` (with entry points `entry`, exits `a`, crossings of cost `q`, centers `cr`, `cm` of
  the rows on the walls) and an
  end `w` on the wall `l + M + 1`, the sum of the signed excesses of the wall portions and the
  crossings equals the telescoped
  expression made of the corrected costs of the wall pieces and the costs `linkCost` of the
  crossings.
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkExcessAux

/-- A successful `Option` traversal of a list is the map of a function. -/
theorem mapM_some {α β : Type} [Inhabited β] (F : α → Option β) :
    ∀ (l : List α) (r : List β), l.mapM F = some r →
      ∃ v : α → β, (∀ a ∈ l, F a = some (v a)) ∧ r = l.map v := by
  intro l
  induction l with
  | nil =>
    intro r h
    cases h
    exact ⟨fun _ => default, by simp, rfl⟩
  | cons a l ih =>
    intro r h
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r₁, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, hr₁⟩ := ih r₁ h₁
    simp only [pure, Option.some.injEq] at h
    classical
    refine ⟨fun a' => if a' = a then b else v a', fun a' ha' => ?_, ?_⟩
    · by_cases haa : a' = a
      · subst haa; simpa using hb
      · have : a' ∈ l := by simpa [haa] using ha'
        simp [haa, hv a' this]
    · rw [← h, hr₁]
      simp only [List.map_cons, ite_true]
      congr 1
      refine List.map_congr_left fun a' ha' => ?_
      by_cases haa : a' = a
      · subst haa
        have := (hv a' ha').symm.trans hb
        simp [Option.some.injEq] at this
        simp [this]
      · simp [haa]

/-- The integer-indexed list `0, …, N - 1` as it is produced by the coercion of `List.range N`. -/
theorem range_cast (N : ℕ) :
    (do let a ← List.range N; pure (a : ℤ) : List ℤ) = (List.range N).map (fun i : ℕ => (i : ℤ)) :=
      by
  simpa only [List.pure_def, List.bind_eq_flatMap] using List.map_eq_flatMap.symm

/-- The sum of the excesses of a flattened family of walks. -/
theorem sum_flatten_range {α : Type} (E : α → ℝ) (v : ℕ → List α) (N : ℕ) :
    ((((List.range N).map v).flatten).map E).sum = ∑ i ∈ Finset.range N, ((v i).map E).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    simp

/-- The sum of the values on the integer-indexed list produced by the coercion of `List.range N`. -/
theorem sum_flatten_cast {α : Type} (E : α → ℝ) (v : ℤ → List α) (N : ℕ) :
    ((((do let a ← List.range N; pure (a : ℤ) : List ℤ).map v).flatten).map E).sum =
      ∑ i ∈ Finset.range N, ((v i).map E).sum := by
  rw [range_cast, List.map_map]
  exact sum_flatten_range E (fun i : ℕ => v i) N

/-- A segment between two occurrence indices exists only in order. -/
theorem le_of_occSegment_eq_some {p : ParametrizedWalk} {a b : ℤ} {w : AnyWalk}
    (h : occSegment p a b = some w) : a ≤ b := by
  by_contra hlt
  rw [occSegment_eq_none_of_lt p (not_le.mp hlt)] at h
  cases h

/-- The real sum of `EReal` coercions. -/
theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The excess of a concatenation of walks is the sum of the excesses. -/
theorem concatList_excess (h : Plane →L[ℝ] ℝ) (ω : Config) :
    ∀ (l : List AnyWalk) (w : AnyWalk), concatList l = some w →
      AnyWalk.excess h n ω w = (l.map (AnyWalk.excess h n ω)).sum := by
  intro l
  induction l with
  | nil => intro w hw; simp [concatList] at hw
  | cons a ws ih =>
    intro w hw
    cases ws with
    | nil =>
      simp only [concatList, Option.some.injEq] at hw
      simp [hw]
    | cons b ws' =>
      have hw' : (concatList (b :: ws')).bind (fun v => a.append? v) = some w := by
        simpa [concatList] using hw
      obtain ⟨v, hv, hav⟩ := Option.bind_eq_some_iff.mp hw'
      rw [ColumnWalkExcessAux.append_excess h ω hav, ih v hv]
      simp

/-- The sum over a half-open interval of integers is the sum over `range` of the shifted terms. -/
theorem sum_Ico_int {M : Type*} [AddCommMonoid M] (a b : ℤ) (F : ℤ → M) :
    ∑ j ∈ Finset.Ico a b, F j = ∑ i ∈ Finset.range (b - a).toNat, F (a + (i : ℤ)) := by
  rw [Int.Ico_eq_finset_map, Finset.sum_map]
  rfl

/-- The telescoping identity (see the module docstring). Everything is a real number; `S j x y` is
the signed excess on the wall
`j` between the occurrences `x, y`, `ψ j` the gauge of the wall `j`, `LC j` the cost of the
  crossing in the column `j`
(`hLC`), `cm j` the center of the wall `j` at the row of the column `j - 1`. -/
theorem telescope (S : ℤ → ℝ → ℝ → ℝ) (ψ : ℤ → ℝ → ℝ)
    (hS : ∀ j x y z, S j x y + S j y z = S j x z)
    (a a' cr cm q LC : ℤ → ℝ)
    (hLC : ∀ j, LC j = (S j (cr j) (a j) - ψ j (a j) + ψ j (cr j)) + q j - ψ (j + 1) (a' j) + ψ j (a
    j) +
      (S (j + 1) (a' j) (cm (j + 1)) - ψ (j + 1) (cm (j + 1)) + ψ (j + 1) (a' j)))
    (wl : ℝ) (l : ℤ) (M : ℕ) (w : ℝ) :
    (∑ i ∈ Finset.range (M + 1),
        (S (l + i) (if i = 0 then wl else a' (l + i - 1)) (a (l + i)) + q (l + i))) +
      S (l + ((M : ℤ) + 1)) (a' (l + M)) w =
    (-ψ l wl + (S l wl (cr l) - ψ l (cr l) + ψ l wl)) +
      (∑ i ∈ Finset.range (M + 1), LC (l + i)) +
      (∑ i ∈ Finset.range M,
        (S (l + (i + 1)) (cm (l + (i + 1))) (cr (l + (i + 1))) - ψ (l + (i + 1)) (cr (l + (i + 1)))
        +
          ψ (l + (i + 1)) (cm (l + (i + 1))))) +
      ((S (l + ((M : ℤ) + 1)) (cm (l + ((M : ℤ) + 1))) w - ψ (l + ((M : ℤ) + 1)) w +
          ψ (l + ((M : ℤ) + 1)) (cm (l + ((M : ℤ) + 1)))) +
        ψ (l + ((M : ℤ) + 1)) w) := by
  induction M generalizing w with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Finset.sum_range_zero, Nat.cast_zero, add_zero,
    ite_true, hLC]
    have := hS l wl (cr l) (a l)
    have := hS (l + 1) (a' l) (cm (l + 1)) w
    linarith
  | succ M ih =>
    have h := ih (a (l + ((M : ℤ) + 1)))
    have e3 : l + ((M : ℤ) + 1) - 1 = l + (M : ℤ) := by ring
    have e4 : (l + ((M : ℤ) + 1 + 1)) = l + ((M : ℤ) + 1) + 1 := by ring
    simp only [Finset.sum_range_succ, Nat.succ_ne_zero, ite_false, Nat.cast_succ, e3, e4] at h ⊢
    have h1 := hLC (l + ((M : ℤ) + 1))
    have h2 := hS (l + ((M : ℤ) + 1)) (cm (l + ((M : ℤ) + 1))) (cr (l + ((M : ℤ) + 1))) (a (l + ((M
    : ℤ) + 1)))
    have h3 := hS (l + ((M : ℤ) + 1) + 1) (a' (l + ((M : ℤ) + 1))) (cm (l + ((M : ℤ) + 1) + 1)) w
    linarith

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkExcessAux
