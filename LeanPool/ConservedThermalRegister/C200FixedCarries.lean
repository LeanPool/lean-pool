/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.BlockAssembly

/-! # Conditioning on signed carry terminals preserves the native charge information -/

@[expose] public section

namespace C200.Coding
open U3 Finset C200.Entropy.Pulse
noncomputable section

/-- Reassemble the K contiguous charge blocks in the original global group;
the input includes their actual signed terminal pairs. -/
def glued (k n : ℕ) (terminal : Fin k → Carry) (a : Fin k → G n) : G (k * n) :=
  ∑ i : Fin k, readWindow (k * n) (n * i.val) n (a i) (terminal i)

/-- At fixed terminals the reconstruction is just one canonical full address
followed by a fixed group translation, including for restricted block supports. -/
theorem glued_eq (k n : ℕ) (terminal : Fin k → Carry) (a : Fin k → G n) :
    glued k n terminal a =
      U3.addr ((blockEquiv Bool k n).symm (fun i => (addressEquiv n).symm (a i))) +
      ∑ i : Fin k, Entropy.Pulse.residual (k * n) (n * i.val) (terminal i) := by
  let v := (blockEquiv Bool k n).symm (fun i => (addressEquiv n).symm (a i))
  have h := Q_blocks U3.bit v
  change U3.addr v = _ at h
  have pe : blockEquiv Bool k n v = fun i => (addressEquiv n).symm (a i) :=
    (blockEquiv Bool k n).apply_symm_apply _
  rw [pe] at h
  unfold glued; simp only [readWindow, sum_add_distrib]; rw [←h]

/-- For *any* fixed signed terminal tuple, not merely a likely tuple, the map
from the entire vector of local native charges to global charge is injective. -/
theorem glued_injective (k n : ℕ) (terminal : Fin k → Carry) :
    Function.Injective (glued k n terminal) := by
  intro a b h
  rw [glued_eq, glued_eq, add_left_inj] at h
  have s := (blockEquiv Bool k n).symm.injective (U3.addr_injective _ h)
  funext i
  exact (addressEquiv n).symm.injective (congrFun s i)

/-- The same injectivity holds for arbitrarily many charge rows even when all
K rows share the same raw blank; this does not assume independent row noise. -/
theorem glued_bundle_injective (q k n : ℕ) (terminal : Fin q → Fin k → Carry) :
    Function.Injective (fun a : Fin q → Fin k → G n =>
      fun i => glued k n (terminal i) (a i)) := by
  intro a b h; funext i; exact glued_injective k n _ (congrFun h i)

end
end C200.Coding
