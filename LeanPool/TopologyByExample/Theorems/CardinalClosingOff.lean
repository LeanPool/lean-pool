/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClosureCardinality
public import LeanPool.TopologyByExample.Theorems.SuccessorCardinalStages

/-!
# The cardinal closing-off construction

At each stage, take the earlier union, add a point outside each union of kappa
many prescribed neighbourhoods which fails to cover the space, and close the
result. A successor-cardinal sequence gives a small closed set saturated for
these choices. The set and the full recursion are constructed explicitly.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology Cardinal Function Order

namespace TopologyByExample.CardinalFunctions.ClosingOff

universe u
variable {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}}
variable (U : X → κ.out → Set X) (x₀ : X)

/-- The union prescribed by a kappa-indexed family of local indices and centres. -/
def prescribedUnion (H : Set X) (f : κ.out → H × κ.out) : Set X :=
  ⋃ i, U (f i).1.val (f i).2

/-- Choose a point outside a prescribed union when possible, with a fixed fallback. -/
def outside (H : Set X) (f : κ.out → H × κ.out) : X := by
  classical
  exact if h : (prescribedUnion U H f)ᶜ.Nonempty then h.choose else x₀

omit [TopologicalSpace X] in
/-- The chosen point avoids every prescribed union that omits a point. -/
theorem outside_not_mem (H : Set X) (f : κ.out → H × κ.out)
    (h : (prescribedUnion U H f)ᶜ.Nonempty) : outside U x₀ H f ∉ prescribedUnion U H f := by
  simp only [outside, dite_eq_left h]
  exact h.choose_spec

/-- Add all outside witnesses, the fixed point and the current set, then close. -/
def extension (H : Set X) : Set X :=
  closure (insert x₀ (H ∪ range (outside U x₀ H)))

/-- Each extension is closed. -/
theorem isClosed_extension (H : Set X) : IsClosed (extension U x₀ H) :=
  isClosed_closure

/-- The fixed point belongs to every extension. -/
theorem point_mem_extension (H : Set X) : x₀ ∈ extension U x₀ H :=
  subset_closure (mem_insert _ _)

/-- Each extension contains its input. -/
theorem subset_extension (H : Set X) : H ⊆ extension U x₀ H :=
  fun _ hx => subset_closure (mem_insert_of_mem _ (Or.inl hx))

/-- Each selected outside witness belongs to the extension. -/
theorem outside_mem_extension (H : Set X) (f : κ.out → H × κ.out) :
    outside U x₀ H f ∈ extension U x₀ H :=
  subset_closure (mem_insert_of_mem _ (Or.inr (mem_range_self f)))

omit [TopologicalSpace X] in
/-- The family of kappa-indexed choices over a small set has size at most two to kappa. -/
theorem cardinal_choices_le (hκ : ℵ₀ ≤ κ) {H : Set X} (hH : #H ≤ 2 ^ κ) :
    #(κ.out → H × κ.out) ≤ 2 ^ κ := by
  have hκμ : κ ≤ 2 ^ κ := (cantor κ).le
  have hμ : ℵ₀ ≤ 2 ^ κ := hκ.trans hκμ
  have hp : #(H × κ.out) ≤ 2 ^ κ := by
    calc
      #(H × κ.out) = #H * κ := by simp only [mk_prod, mk_out, lift_id]
      _ ≤ (2 ^ κ) * (2 ^ κ) := mul_le_mul' hH hκμ
      _ = 2 ^ κ := mul_eq_self hμ
  calc
    #(κ.out → H × κ.out) = #(H × κ.out) ^ κ := by
      simp only [mk_arrow, lift_id, mk_out]
    _ ≤ (2 ^ κ) ^ κ := power_le_power_right hp
    _ = 2 ^ κ := by rw [← power_mul, mul_eq_self hκ]

/-- One extension preserves the cardinality bound under the uniform character bound. -/
theorem cardinal_extension_le [T2Space X] (hκ : ℵ₀ ≤ κ)
    (hχ : ∀ x : X, localCharacter x ≤ κ) {H : Set X} (hH : #H ≤ 2 ^ κ) :
    #(extension U x₀ H) ≤ 2 ^ κ := by
  apply cardinal_closure_le_two_power hκ hχ
  have hμ : ℵ₀ ≤ 2 ^ κ := hκ.trans (cantor κ).le
  have hr : #(range (outside U x₀ H)) ≤ 2 ^ κ :=
    mk_range_le.trans (cardinal_choices_le hκ hH)
  calc
    #(insert x₀ (H ∪ range (outside U x₀ H)) : Set X) ≤
        #(H ∪ range (outside U x₀ H) : Set X) + 1 :=
      mk_insert_le
    _ ≤ (#H + #(range (outside U x₀ H))) + 1 := add_le_add (mk_union_le _ _) le_rfl
    _ ≤ ((2 ^ κ) + (2 ^ κ)) + 1 := add_le_add (add_le_add hH hr) le_rfl
    _ = 2 ^ κ := by rw [add_eq_self hμ, add_one_eq hμ]

/-- The sequence obtained by closing the extended union of all preceding stages. -/
def stages : SuccessorStages.Stage κ → Set X :=
  wellFounded_lt.fix fun a old =>
    extension U x₀ (⋃ b : Iio a, old b.val b.property)

/-- The union strictly before a stage. -/
def past (a : SuccessorStages.Stage κ) : Set X := ⋃ b : Iio a, stages U x₀ b.val

/-- The recursive equation for each stage, including limit stages. -/
theorem stages_eq (a : SuccessorStages.Stage κ) :
    stages U x₀ a = extension U x₀ (past U x₀ a) := by
  rw [stages, WellFounded.fix_eq]
  rfl

/-- Every earlier point survives in the current stage. -/
theorem past_subset_stages (a : SuccessorStages.Stage κ) :
    past U x₀ a ⊆ stages U x₀ a := by
  rw [stages_eq]
  exact subset_extension U x₀ _

/-- Every stage contains the fixed point. -/
theorem point_mem_stages (a : SuccessorStages.Stage κ) : x₀ ∈ stages U x₀ a := by
  rw [stages_eq]
  exact point_mem_extension U x₀ _

/-- Every stage is closed. -/
theorem isClosed_stages (a : SuccessorStages.Stage κ) : IsClosed (stages U x₀ a) := by
  rw [stages_eq]
  exact isClosed_extension U x₀ _

/-- Every constructed stage has size at most two to kappa. -/
theorem cardinal_stages_le [T2Space X] (hκ : ℵ₀ ≤ κ)
    (hχ : ∀ x : X, localCharacter x ≤ κ) (a : SuccessorStages.Stage κ) :
    #(stages U x₀ a) ≤ 2 ^ κ := by
  induction a using
      (wellFounded_lt : WellFounded ((· < ·) : SuccessorStages.Stage κ → _ → Prop)).induction
      with
  | h a ih =>
    rw [stages_eq]
    apply cardinal_extension_le U x₀ hκ hχ
    calc
      #(past U x₀ a) ≤ #(Iio a) * ⨆ b : Iio a, #(stages U x₀ b.val) := mk_iUnion_le _
      _ ≤ (2 ^ κ) * (2 ^ κ) := mul_le_mul'
        ((SuccessorStages.cardinal_Iio_le a).trans (cantor κ).le)
        (ciSup_le' fun b => ih b.val b.property)
      _ = 2 ^ κ := mul_eq_self (hκ.trans (cantor κ).le)

/-- The complete union of the successor-cardinal construction. -/
def carrier : Set X := ⋃ a, stages U x₀ a

/-- The final union contains the fixed point. -/
theorem point_mem_carrier (hκ : ℵ₀ ≤ κ) : x₀ ∈ carrier U x₀ := by
  obtain ⟨a⟩ := SuccessorStages.nonempty_stage hκ
  exact mem_iUnion.mpr ⟨a, point_mem_stages U x₀ a⟩

/-- The final union still has size at most two to kappa. -/
theorem cardinal_carrier_le [T2Space X] (hκ : ℵ₀ ≤ κ)
    (hχ : ∀ x : X, localCharacter x ≤ κ) : #(carrier U x₀) ≤ 2 ^ κ := by
  calc
    #(carrier U x₀) ≤ #(SuccessorStages.Stage κ) * ⨆ a, #(stages U x₀ a) := mk_iUnion_le _
    _ ≤ (2 ^ κ) * (2 ^ κ) := mul_le_mul'
      (by rw [SuccessorStages.cardinal_stage]; exact succ_le_of_lt (cantor κ))
      (ciSup_le' fun a => cardinal_stages_le U x₀ hκ hχ a)
    _ = 2 ^ κ := mul_eq_self (hκ.trans (cantor κ).le)

/-- Every small subset of the union is contained in the history before some stage. -/
theorem exists_past_superset (hκ : ℵ₀ ≤ κ) {A : Set X} (hA : A ⊆ carrier U x₀)
    (hcard : #A ≤ κ) : ∃ a, A ⊆ past U x₀ a := by
  classical
  choose f hf using fun x : A => mem_iUnion.mp (hA x.property)
  obtain ⟨a, ha⟩ := SuccessorStages.exists_strict_upper_bound hκ hcard f
  refine ⟨a, fun x hx => ?_⟩
  exact mem_iUnion.mpr ⟨⟨f ⟨x, hx⟩, ha ⟨x, hx⟩⟩, hf ⟨x, hx⟩⟩

/-- The final union is closed, by the small closure-witness theorem. -/
theorem isClosed_carrier (hκ : ℵ₀ ≤ κ) (hχ : ∀ x : X, localCharacter x ≤ κ) :
    IsClosed (carrier U x₀) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨A, hA, hcard, hxA⟩ := exists_small_closure_witness hκ hx (hχ x)
  obtain ⟨a, hAa⟩ := exists_past_superset U x₀ hκ hA hcard
  have hxstage : x ∈ stages U x₀ a :=
    closure_minimal (hAa.trans (past_subset_stages U x₀ a)) (isClosed_stages U x₀ a) hxA
  exact mem_iUnion.mpr ⟨a, hxstage⟩

/-- The final union contains an outside witness for every noncovering prescribed family. -/
theorem saturated (hκ : ℵ₀ ≤ κ) (f : κ.out → carrier U x₀ × κ.out)
    (h : (prescribedUnion U (carrier U x₀) f)ᶜ.Nonempty) :
    ∃ x ∈ carrier U x₀, x ∉ prescribedUnion U (carrier U x₀) f := by
  classical
  let A : Set X := range (fun i => (f i).1.val)
  have hA : A ⊆ carrier U x₀ := by
    rintro x ⟨i, rfl⟩
    exact (f i).1.property
  have hcard : #A ≤ κ := mk_range_le.trans_eq (mk_out κ)
  obtain ⟨a, hAa⟩ := exists_past_superset U x₀ hκ hA hcard
  let g : κ.out → past U x₀ a × κ.out :=
    fun i => (⟨(f i).1.val, hAa (mem_range_self i)⟩, (f i).2)
  refine ⟨outside U x₀ (past U x₀ a) g, ?_, outside_not_mem U x₀ _ g h⟩
  apply mem_iUnion.mpr
  refine ⟨a, ?_⟩
  rw [stages_eq]
  exact outside_mem_extension U x₀ _ g

end TopologyByExample.CardinalFunctions.ClosingOff
