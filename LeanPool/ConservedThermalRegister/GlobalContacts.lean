/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.GlobalFidelity

/-! # Native contacts and uniqueness of the complete physical proposal bank -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
/-- A physical reservoir contact at site p in the full unbounded array. -/
def unit (N p : ℕ) (k : Fin N) : ℤ :=
  delta k.val p
private theorem unit_left (A B p : ℕ) (hp : p < A) :
    Fin.append (unit A p) (0 : Fin B → ℤ) = unit (A + B) p :=
  by
  funext i; apply Fin.addCases (motive := fun i => _ = _) _ _ i
  · intro k; simp [unit, delta]
  · intro k; simp [unit, delta]; omega
private theorem unit_right (A B p : ℕ) :
    Fin.append (0 : Fin A → ℤ) (unit B p) = unit (A + B) (A + p) :=
  by
  funext i; apply Fin.addCases (motive := fun i => _ = _) _ _ i
  · intro k; simp [unit, delta]; omega
  · intro k; simp [unit, delta]
/-- Which of the three reservoir contacts on which of the actual patches. -/
def Contact : List ℕ → Type
  | [] => Fin 0
  | _ :: ns => Fin 3 ⊕ Contact ns
/-- The finite alphabet of contacted sites, not an approximated spatial grid. -/
instance contactFin : (ns : List ℕ) → Fintype (Contact ns)
  | [] => inferInstanceAs (Fintype (Fin 0))
  | _ :: ns =>
    letI := contactFin ns;
    inferInstanceAs (Fintype (Fin 3 ⊕ Contact ns))
/-- A legal contact's signed spatial index in the concatenated raw register. -/
def site : (ns : List ℕ) → Contact ns → ℕ
  | [], i => Fin.elim0 i
  | n :: _, .inl k => contact n k
  | n :: ns, .inr j => n + 3 + site ns j
private theorem cpos (n : ℕ) (i : Fin 3) : contact n i < n + 3 := by
  unfold contact
  split_ifs <;> omega
private theorem cinj (n : ℕ) : Function.Injective (contact n) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp [contact] at *
/-- Every contact site lies on the original finite chain. -/
theorem site_bound (ns : List ℕ) (c : Contact ns) : site ns c < lengthSum ns := by
  induction ns with
  | nil => exact Fin.elim0 c
  | cons n ns ih =>
    rcases c with i | j
    · change contact n i < n + 3 + lengthSum ns; have := cpos n i; omega
    · change n + 3 + site ns j < n + 3 + lengthSum ns; exact Nat.add_lt_add_left (ih j) _
/-- Distinct labeled contacts are genuinely different raw sites, including across boundaries.
-/
theorem site_injective (ns : List ℕ) : Function.Injective (site ns) := by
  induction ns with
  | nil => intro i; exact Fin.elim0 i
  | cons n ns ih =>
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (cinj n h)
      | inr j => change contact n i = n + 3 + site ns j at h; have := cpos n i; omega
    | inr i =>
      cases b with
      | inl j => change n + 3 + site ns i = contact n j at h; have := cpos n j; omega
      | inr j => exact congrArg Sum.inr (ih (Nat.add_left_cancel h))
/-- The bank contains the physical unit vector at each of its distinct reservoir contacts. -/
theorem all_contacts (ns : List ℕ) (c : Contact ns) :
    ∃ i : Label ns, col ns i = unit (lengthSum ns) (site ns c) := by
  induction ns with
  | nil => exact Fin.elim0 c
  | cons n ns ih =>
    cases c with
    | inl c => exact ⟨.inl (.inr c), unit_left (n + 3) _ _ (cpos n c)⟩
    | inr c =>
      obtain ⟨j, h⟩ := ih c
      refine ⟨.inr j, ?_⟩
      change
        Fin.append (0 : Fin (n + 3) → ℤ) (col ns j) =
          unit (n + 3 + lengthSum ns) (n + 3 + site ns c)
      rw [h, unit_right]
/-- There are exactly three actual reservoir contacts per nonoverlapping patch. -/
theorem contact_card (ns : List ℕ) : Fintype.card (Contact ns) = 3 * ns.length := by
  induction ns with
  | nil => exact Fintype.card_fin 0
  | cons n ns ih =>
    change Fintype.card (Fin 3 ⊕ Contact ns) = _
    rw [Fintype.card_sum, ih]
    simp only [Fintype.card_fin, List.length_cons]
    omega
/-- Original anchors and terminal tip are included; the number of additional distinct dry
contacts is at most m. No extra uncounted reservoirs are needed. -/
theorem anchor_and_tip {d m : ℕ} (hm : 0 < m) (hd : m ≤ d) :
    let ns := design d m
    (∃ c : Contact ns, site ns c = 0) ∧
      (∃ c : Contact ns, site ns c = 1) ∧
        (∃ c : Contact ns, site ns c + 1 = d + 2) ∧ Fintype.card (Contact ns) - 2 ≤ m :=
  by
  have nz := (design_size hm hd).2.1
  have de : lengthSum (design d m) = d + 2 := (design_size hm hd).2.2.2.1
  have last (ns : List ℕ) (hn : 0 < ns.length) :
    ∃ c : Contact ns, site ns c + 1 = lengthSum ns := by
    induction ns with
    | nil => simp at hn
    | cons n ns ih =>
      by_cases e : ns = []
      · subst ns; exact ⟨Sum.inl 2, by simp [site, contact, lengthSum]⟩
      · obtain ⟨c, h⟩ := ih (List.length_pos_iff.mpr e)
        refine ⟨Sum.inr c, ?_⟩; change n + 3 + site ns c + 1 = n + 3 + lengthSum ns; omega
  have first (ns : List ℕ) (hn : 0 < ns.length) :
    (∃ c : Contact ns, site ns c = 0) ∧ (∃ c : Contact ns, site ns c = 1) := by
    cases ns with
    | nil => simp at hn
    | cons n ns =>
      exact ⟨⟨Sum.inl 0, by simp [site, contact]⟩, ⟨Sum.inl 1, by simp [site, contact]⟩⟩
  obtain ⟨l, r⟩ := first _ nz
  obtain ⟨c, h⟩ := last _ nz
  exact ⟨l, r, ⟨c, h.trans de⟩, by rw [contact_card]; exact (design_size hm hd).2.2.1⟩
end C200.Physical.Patch.Array
