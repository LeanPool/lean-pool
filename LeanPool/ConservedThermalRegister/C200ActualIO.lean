/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdInnerMachine

/-! # Exact source and target substitutions for the constructive frozen code -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding C200.Coding.InnerScan C200.Entropy.Pulse U3 Finset
variable {L k m n b : ℕ}

/-- Concatenate the actual recovered native block bit buffers and fill only
the originally unused suffix with zeros. -/
def placeBuf (b : ℕ) (g : Fin n → G L) : Fin (n * L + b) → Bool :=
  let tab := Vector.ofFn fun i : Fin n => (unpackBuf L ((g i).val : ℤ)).1
  Fin.append ((blockEquiv Bool n L).symm (fun i j => tab[i][j])) (fun _ => false)

/-- The physical initial binary command is the same for every selected address;
replacing the abstract address inverse does not change the stored command. -/
theorem placeBuf_eq (b : ℕ) (g : Fin n → G L) : placeBuf b g = placed b g :=
  by
  have row (i : Fin n) (j : Fin L) :
    (unpackBuf L ((g i).val : ℤ)).1[j] = (addressEquiv L).symm (g i) j :=
    ((unpackBuf_spec ..).1 j).trans (congrFun (unpack_eq ..) j)
  simp only [placeBuf, ZMod.natCast_val, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, placed]
  congr 2; funext i j; simpa using row i j

/-- Apply the executable hard decision to a cached global packet. Retained-rank
inversion and erasure-to-zero are explicit parameters shared with the outer field. -/
def observedSymbol {F : Type*} [Zero F] (tab : Tables L k m) (back : Fin (2 * m) → F)
    (ys : Vector (Vector Bool (n * L + b)) (k + 1)) (i : Fin n) : F :=
  ((decideBlock tab (localPacket ys (L * i.val) L (block_fits L b i))).map back).getD 0

/-- The computed observer, for any possible input and any retained-symbol map,
coincides with the original paper readSymbol at the exact same block. -/
theorem observedSymbol_eq {F : Type*} [Zero F] (tab : Tables L k m) (back : Fin (2 * m) → F)
    (c : Fin (2 * m) → G L) (A : Side L k → Finset (G L))
    (eq :
      ∀ v,
        decideBlock tab v =
          hardIndex c A (vectorWindow k ((n * L + b) ^ 2) (weightAt L L) (weightAt L (L - 1)))
            v)
    (i : Fin n) (y : Fin (k + 1) → G (n * L + b)) :
    observedSymbol tab back (observedBuf y).1 i = readSymbol c A back i y := by
  unfold observedSymbol readSymbol; rw [localPacket_eq, eq]

end C200.Coding.InnerBits
