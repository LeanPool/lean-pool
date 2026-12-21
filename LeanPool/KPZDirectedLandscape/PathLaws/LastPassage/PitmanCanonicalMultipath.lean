/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AdjacentPitmanManyRowMultipath
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanCanonicalWord

/-! # Pitman canonical multipath -/

@[expose] public section

namespace PathLaws.DL

/-- The accepted `adjacentPitmanUpdate_multipath` invariance extends to every
finite word of adjacent updates, in list order. -/
theorem pitmanWordAction_multipath {n k : ℕ} (ℓ : ℤ) (w : List ℕ)
    (f : Fin (k + 1) → NonnegativePath) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible k ℓ xy)
    (hnonneg : ∀ i, 0 ≤ (xy i).val.1) :
    disjointFamilyLastPassage
      (fun j => ⟨fun t => f j.rev (Real.toNNReal t),
        (f j.rev).continuous.comp continuous_real_toNNReal⟩) xy h =
    disjointFamilyLastPassage
      (fun j => ⟨fun t => pitmanWordAction w f j.rev (Real.toNNReal t),
        (pitmanWordAction w f j.rev).continuous.comp continuous_real_toNNReal⟩) xy h := by
  -- A valid step is the accepted adjacent update; an invalid step is the identity.
  have hstep (i : ℕ) (g : Fin (k + 1) → NonnegativePath) :
      disjointFamilyLastPassage
        (fun j => ⟨fun t => g j.rev (Real.toNNReal t),
          (g j.rev).continuous.comp continuous_real_toNNReal⟩) xy h =
      disjointFamilyLastPassage
        (fun j => ⟨fun t => pitmanStep i g j.rev (Real.toNNReal t),
          (pitmanStep i g j.rev).continuous.comp continuous_real_toNNReal⟩) xy h := by
    by_cases hi : i + 1 < k + 1
    · simpa only [pitmanStep, dite_eq_left hi] using
        adjacentPitmanUpdate_multipath ℓ (⟨i, by omega⟩ : Fin (k + 1)) hi g xy h hnonneg
    · simp only [pitmanStep, dite_eq_right hi]
  -- Apply the first step and then iterate on the remaining list.
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    change _ = disjointFamilyLastPassage
      (fun j => ⟨fun t => pitmanWordAction w (pitmanStep i f) j.rev (Real.toNNReal t),
        (pitmanWordAction w (pitmanStep i f) j.rev).continuous.comp
          continuous_real_toNNReal⟩) xy h
    exact (hstep i f).trans (ih (pitmanStep i f))

/-- The accepted `adjacentPitmanUpdate_multipath` invariance holds for the
canonical finite action of DOV E:red-decomp and E:sWf-melon. -/
theorem pitmanCanonicalAction_multipath {n k : ℕ} (ℓ : ℤ)
    (f : Fin (k + 1) → NonnegativePath) (xy : Fin n → TimeInterval)
    (h : DisjointFamilyAdmissible k ℓ xy)
    (hnonneg : ∀ i, 0 ≤ (xy i).val.1) :
    disjointFamilyLastPassage
      (fun j => ⟨fun t => f j.rev (Real.toNNReal t),
        (f j.rev).continuous.comp continuous_real_toNNReal⟩) xy h =
    disjointFamilyLastPassage
      (fun j => ⟨fun t => pitmanCanonicalAction f j.rev (Real.toNNReal t),
        (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩) xy h := by
  -- Specialize the word invariance to the canonical triangular word.
  exact pitmanWordAction_multipath ℓ (pitmanCanonicalWord (k + 1)) f xy h hnonneg

end PathLaws.DL
