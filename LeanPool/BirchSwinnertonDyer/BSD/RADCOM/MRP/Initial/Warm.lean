/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Post.Grove
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Law.Seed

/-!
# Initial terms
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C05.World

/-- There are seeded groves with unbounded n and vanishing trace loss,
uniform constants, on the given working set of axes. The probe axes too lie
in that set. -/
def Warm {T : Tower} {C : Sheet} [C.Tensor] [C.Length] [C.Complete]
    (W : World T C) (work : Set ℕ) : Prop :=
  ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ), ∀ N : ℕ, ∃ n ≥ N, ∃ R ≥ 2,
    ∃ G : Post.Grove C (launchDims R),
      G.OK W ∧ G.work = work ∧ ↑G.coords.axes ⊆ work ∧
      (G.orchard W).Seeded C K γ n (N + 1 : ℝ)⁻¹

end OAI.NumberTheory.BSD.RADCOM.C05.World
