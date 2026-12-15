/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Complete.Sampling

/-!
# Decode in complete
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Mix C185Grade C185Square C185Multi C185Fine C185Collar
namespace C185Complete
variable {N q : ℕ}
private theorem represented (hq : 21 ≤ q) {j : BlockID N} (hj : j ∉ terminal (Cuts N q hq))
    (e : EdgesIn (Cuts N q hq) j) :
    ∃ z : Fin (copies N q) × Fin (q-1), sampleEdge hq (serial N q z.1) z.2=e.val := by
  have H : Regular (Cuts N q hq) j := ⟨⟨⟨vLeft e.val,e.property.1⟩⟩,hj⟩
  obtain ⟨b,rfl⟩ := regular_is_chart hq H
  obtain ⟨k,hk⟩ := (edge_chart hq b).2 e
  refine ⟨⟨(serial N q).symm b,k⟩,?_⟩
  rw [Equiv.apply_symm_apply]
  exact congrArg Subtype.val hk

/-- Restrict the observed field to the internal edges of each cut-delimited block. -/
def groups (C : Finset (Column N)) (w : Field N) : BlockWords C := fun _ e => w e.val

/-- Use retained words in regular blocks and a seed field in the terminal blocks. -/
@[no_expose] def refill (hq : 21 ≤ q) (z : Data N q × Field N) : BlockWords (Cuts N q hq) := by
  classical
  exact fun j e => if h : j∈terminal (Cuts N q hq) then z.2 e.val else
    let p := (represented hq h e).choose
    z.1 p.1 p.2

theorem uses_only_blocks (hq : 21 ≤ q) (s : ℝ) (x y : Site N → ℝ) :
    refill hq (read hq (squareField N s x), squareField N s y) =
    assembleWords (Cuts N q hq) (terminal (Cuts N q hq)) s (portion _ (terminal (Cuts N q hq))ᶜ
      (squareField N s x)) y := by
  classical
  funext j e
  by_cases h : j∈terminal (Cuts N q hq)
  · simp only [refill,assembleWords,h,↓reduceDIte];rfl
  · simp only [refill,assembleWords,h,↓reduceDIte,portion,read]
    rw [(represented hq h e).choose_spec]

/-- Assemble block words into a field, assigning zero to edges deleted by cuts. -/
def place (C : Finset (Column N)) (v : BlockWords C) (e : Edge N) : Fin 3 := by
  classical
  exact if h : deleted C e then 0 else
    v (blockID C (vLeft e)) ⟨e,rfl,((same_block_iff C e).mpr h).symm⟩
theorem place_groups (C : Finset (Column N)) (w : Field N) :
    place C (groups C w) = blank ((seams C).map atEdge) w := by
  classical
  funext e; by_cases h : deleted C e
  · have he := (seam_membership C e).mpr h; simp [place,h,blank,he]
  · have he := mt (seam_membership C e).mp h; simp [place,h,blank,he,groups]

theorem law_groups (C : Finset (Column N)) (μ : Measure ℝ) (s : ℝ) :
    law (grid N μ) (groups C ∘ squareField N s) =
      fun v => (grid N μ).real (box C Finset.univ s v) := by
  funext v; unfold law
  apply congrArg ((grid N μ).real)
  ext x
  change (groups C (squareField N s x)=v) ↔ _
  have same (j : BlockID N) : groups C (squareField N s x) j = groupWord C s j (sampleGroups C
    x j) := by
    funext e; rfl
  constructor
  · intro h j _
    have e := (same j).symm.trans (congrFun h j)
    simpa only [Finset.mem_univ,↓reduceIte,mem_preimage,mem_singleton_iff] using e
  · intro h; funext j
    apply (same j).trans
    have e := h j (Set.mem_univ _)
    simpa only [Finset.mem_univ,↓reduceIte,mem_preimage,mem_singleton_iff] using e
end C185Complete
