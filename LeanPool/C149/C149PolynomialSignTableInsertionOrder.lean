/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149PolynomialSignTable

/-! Finite order combinatorics for inserting at most one point in each open cell.
The common selected key set has even keys for inserted cell points and odd keys
for the original boundaries. -/

@[expose] public section

namespace C149.PolynomialSignTable

noncomputable section

variable {k : ℕ}

/-- The cell index associated with an interleaved insertion key. -/
def insertionCell (a : Fin (2 * k + 1)) : Fin (k + 1) :=
  ⟨a.val / 2, by have := a.isLt; omega⟩

/-- The retained root index associated with an odd insertion key. -/
def insertionOld (a : Fin (2 * k + 1)) (ha : a.val % 2 = 1) : Fin k :=
  ⟨a.val / 2, by have := a.isLt; omega⟩

/-- The odd key assigned to a retained root. -/
def oldKey (i : Fin k) : Fin (2 * k + 1) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- The even key assigned to a possible inserted root. -/
def newKey (j : Fin (k + 1)) : Fin (2 * k + 1) :=
  ⟨2 * j.val, by have := j.isLt; omega⟩

/-- The retained keys and the keys of active insertion cells. -/
def insertionKeys (active : Fin (k + 1) → Prop) : Finset (Fin (2 * k + 1)) := by
  classical
  exact Finset.univ.filter (fun a => a.val % 2 = 1 ∨ active (insertionCell a))

/-- The root value read from the retained or inserted table according to key parity. -/
def insertionValue (r : Fin k → ℝ) (a : Fin (k + 1) → ℝ)
    (i : Fin (2 * k + 1)) : ℝ :=
  if hi : i.val % 2 = 1 then r (insertionOld i hi) else a (insertionCell i)

lemma oldKey_mem (active : Fin (k + 1) → Prop) (i : Fin k) :
    oldKey i ∈ insertionKeys active := by
  classical
  simp [insertionKeys, oldKey]

lemma newKey_mem {active : Fin (k + 1) → Prop} {j : Fin (k + 1)} (hj : active j) :
    newKey j ∈ insertionKeys active := by
  classical
  unfold insertionKeys
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, Or.inr ?_⟩
  have he : insertionCell (newKey j) = j := by
    apply Fin.ext
    change (2 * j.val) / 2 = j.val
    omega
  simpa only [he] using hj

lemma insertionValue_oldKey (r : Fin k → ℝ) (a : Fin (k + 1) → ℝ) (i : Fin k) :
    insertionValue r a (oldKey i) = r i := by
  have ho : (oldKey i).val % 2 = 1 := by change (2 * i.val + 1) % 2 = 1; omega
  rw [insertionValue, dite_eq_left ho]
  congr 1
  apply Fin.ext
  change (2 * i.val + 1) / 2 = i.val
  omega

lemma insertionValue_newKey (r : Fin k → ℝ) (a : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) : insertionValue r a (newKey j) = a j := by
  simp [insertionValue, newKey, insertionCell]

lemma insertionValue_strictMonoOn {active : Fin (k + 1) → Prop}
    {r : Fin k → ℝ} {a : Fin (k + 1) → ℝ} (hr : StrictMono r)
    (ha : ∀ j, active j → Cell r j (a j)) :
    StrictMonoOn (insertionValue r a) (insertionKeys active : Set (Fin (2 * k + 1))) := by
  classical
  intro x hx y hy hxy
  have hxval : x.val < 2 * k + 1 := x.isLt
  have hyval : y.val < 2 * k + 1 := y.isLt
  have hxyval : x.val < y.val := hxy
  have hxmem := (Finset.mem_filter.mp hx).2
  have hymem := (Finset.mem_filter.mp hy).2
  by_cases hxodd : x.val % 2 = 1 <;> by_cases hyodd : y.val % 2 = 1
  · simp only [insertionValue, dite_eq_left hxodd, dite_eq_left hyodd]
    apply hr
    change x.val / 2 < y.val / 2
    omega
  · simp only [insertionValue, dite_eq_left hxodd, dite_eq_right hyodd]
    have hay := ha (insertionCell y) (hymem.resolve_left hyodd)
    apply hay.1 (insertionOld x hxodd)
    change x.val / 2 < y.val / 2
    omega
  · simp only [insertionValue, dite_eq_right hxodd, dite_eq_left hyodd]
    have hax := ha (insertionCell x) (hxmem.resolve_left hxodd)
    apply hax.2 (insertionOld y hyodd)
    change x.val / 2 ≤ y.val / 2
    omega
  · simp only [insertionValue, dite_eq_right hxodd, dite_eq_right hyodd]
    have hax := ha (insertionCell x) (hxmem.resolve_left hxodd)
    have hay := ha (insertionCell y) (hymem.resolve_left hyodd)
    have hdiv : x.val / 2 < y.val / 2 := by omega
    let i : Fin k := ⟨x.val / 2, by omega⟩
    exact (hax.2 i (by rfl)).trans (hay.1 i hdiv)

/-- A common finite key set gives paired ordered enumerations of both inserted
point sets, together with the common index of every old and new point. -/
theorem paired_interleaving {active : Fin (k + 1) → Prop}
    {r s : Fin k → ℝ} {a b : Fin (k + 1) → ℝ}
    (hr : StrictMono r) (hs : StrictMono s)
    (ha : ∀ j, active j → Cell r j (a j))
    (hb : ∀ j, active j → Cell s j (b j)) :
    ∃ (n : ℕ) (R S : Fin n → ℝ), StrictMono R ∧ StrictMono S ∧
      (∀ t, (∃ i, R i = t) ↔ (∃ i, r i = t) ∨ ∃ j, active j ∧ a j = t) ∧
      (∀ t, (∃ i, S i = t) ↔ (∃ i, s i = t) ∨ ∃ j, active j ∧ b j = t) ∧
      (∀ i, ∃ l, R l = r i ∧ S l = s i) ∧
      (∀ j, active j → ∃ l, R l = a j ∧ S l = b j) := by
  classical
  let keys := insertionKeys active
  let e : Fin keys.card ↪o Fin (2 * k + 1) := keys.orderEmbOfFin rfl
  let R := insertionValue r a ∘ e
  let S := insertionValue s b ∘ e
  have hemem (i : Fin keys.card) : e i ∈ insertionKeys active :=
    Finset.orderEmbOfFin_mem keys rfl i
  have herange {i : Fin (2 * k + 1)} (hi : i ∈ insertionKeys active) : ∃ l, e l = i := by
    have he := Finset.range_orderEmbOfFin keys rfl
    have : i ∈ Set.range e := by rw [he]; exact hi
    exact this
  have hR : StrictMono R := by
    intro x y hxy
    exact insertionValue_strictMonoOn hr ha (hemem x) (hemem y) (e.strictMono hxy)
  have hS : StrictMono S := by
    intro x y hxy
    exact insertionValue_strictMonoOn hs hb (hemem x) (hemem y) (e.strictMono hxy)
  have hold (i : Fin k) : ∃ l, R l = r i ∧ S l = s i := by
    obtain ⟨l, hl⟩ := herange (oldKey_mem active i)
    exact ⟨l, by simp [R, Function.comp_def, hl, insertionValue_oldKey],
      by simp [S, Function.comp_def, hl, insertionValue_oldKey]⟩
  have hnew (j : Fin (k + 1)) (hj : active j) : ∃ l, R l = a j ∧ S l = b j := by
    obtain ⟨l, hl⟩ := herange (newKey_mem hj)
    exact ⟨l, by simp [R, Function.comp_def, hl, insertionValue_newKey],
      by simp [S, Function.comp_def, hl, insertionValue_newKey]⟩
  have hcover (r : Fin k → ℝ) (a : Fin (k + 1) → ℝ) (t : ℝ) :
      (∃ i, (insertionValue r a ∘ e) i = t) ↔
        (∃ i, r i = t) ∨ ∃ j, active j ∧ a j = t := by
    constructor
    · rintro ⟨i, hi⟩
      have himem := (Finset.mem_filter.mp (hemem i)).2
      by_cases hodd : (e i).val % 2 = 1
      · left
        exact ⟨insertionOld (e i) hodd, by simpa [Function.comp_def, insertionValue, hodd] using hi⟩
      · right
        exact ⟨insertionCell (e i), himem.resolve_left hodd,
          by simpa [Function.comp_def, insertionValue, hodd] using hi⟩
    · rintro (⟨i, hi⟩ | ⟨j, hj, ht⟩)
      · obtain ⟨l, hl⟩ := herange (oldKey_mem active i)
        exact ⟨l, by simpa [Function.comp_def, hl, insertionValue_oldKey] using hi⟩
      · obtain ⟨l, hl⟩ := herange (newKey_mem hj)
        exact ⟨l, by simpa [Function.comp_def, hl, insertionValue_newKey] using ht⟩
  exact ⟨keys.card, R, S, hR, hS, hcover r a, hcover s b, hold, hnew⟩


end

end C149.PolynomialSignTable
