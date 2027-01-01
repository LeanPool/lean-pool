/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import LeanPool.Shannon1949.Entropy

/-!
# Secrecy systems

Sections 2 and 6 of the paper. A secrecy system is "a family of uniquely reversible transformations
`T_i` of a set of possible messages into a set of cryptograms, the transformation `T_i` having an
associated probability `p_i`" (p. 662).

"Two secrecy systems will be the same if they consist of the same set of transformations `T_i`,
with the same messages and cryptogram space and the same probabilities for the keys" (p. 662), and
when two keys give the same transformation they "can be grouped together, adding their
probabilities" (p. 671). So what identifies a system is its `law`: the probability of each
transformation.
-/

@[expose] public section

namespace Shannon1949

/-- A secrecy system with messages `M`, keys `K` and cryptograms `E`. -/
structure SecrecySystem (M K E : Type*) where
  /-- The transformation `T_k` that enciphers with the key `k`; it is uniquely reversible. -/
  enc : K → M ↪ E
  /-- The probability of each key. -/
  key : PMF K

namespace SecrecySystem

variable {M K E M' K' : Type*}

/-- The probability of each transformation. Two systems are the same when their laws are. -/
noncomputable def law (T : SecrecySystem M K E) : PMF (M ↪ E) := T.key.map T.enc

/-- The transformations that some key of positive probability gives. -/
noncomputable def trans (T : SecrecySystem M K E) : Set (M ↪ E) := T.law.support

theorem mem_trans {T : SecrecySystem M K E} {a : M ↪ E} :
    a ∈ T.trans ↔ ∃ k ∈ T.key.support, T.enc k = a := by
  simp [trans, law]

theorem trans_nonempty (T : SecrecySystem M K E) : T.trans.Nonempty := T.law.support_nonempty

theorem trans_finite [Finite K] (T : SecrecySystem M K E) : T.trans.Finite :=
  (Set.finite_range T.enc).subset fun _ h => let ⟨k, _, hk⟩ := mem_trans.1 h; ⟨k, hk⟩

/-- The product `T R` (p. 671): encipher with `R`, then with `T`. The keys are independent. -/
noncomputable def comp (T : SecrecySystem M' K' E) (R : SecrecySystem M K M') :
    SecrecySystem M (K' × K) E where
  enc k := (R.enc k.2).trans (T.enc k.1)
  key := indep T.key R.key

theorem comp_law (T : SecrecySystem M' K' E) (R : SecrecySystem M K M') :
    (T.comp R).law = T.law.bind fun t => R.law.map fun r => r.trans t := by
  simp only [law, comp, indep, PMF.map_bind, PMF.map_comp, PMF.bind_map]
  rfl

/-- The inverse system `T⁻¹` of an endomorphic system with finitely many messages. -/
noncomputable def inv [Finite M] (T : SecrecySystem M K M) : SecrecySystem M K M where
  enc k := (Function.Embedding.equivOfFiniteSelfEmbedding (T.enc k)).symm.toEmbedding
  key := T.key

end SecrecySystem

end Shannon1949
