/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Luke Sernau, Anthropic contributors
-/
module

public import LeanPool.GeneralizedRiemannHypothesis.Lib.General.LinearAlgebra.BlockMatrices
public import LeanPool.GeneralizedRiemannHypothesis.Lib.Weil.DualPair.PairReal

-- Adapted for Lean Pool from lsernau/grh-lean, compact edition (72fead1).

/-! Part of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth, rapid decay (known
result; see Lib.Weil.DualPair.KernelDecay).

This file: Finite vectors of the Weil representation are fixed by open subgroups. -/

@[expose] public section

namespace GRH

/-- Every f in the finite part of the data space of Hom(S,T) is fixed, under the representation
`pairWeil` with characters a, b, by K × K' for some open subgroups K, K' of the two finite
adelic unitary groups. -/
lemma exists_level_pairWeil {E n n' s s'} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype n']
    {S : Space E n s} {T : Space E n' s'} a b {f} (hf : f ∈ (S.hom T).finitePart) :
    ∃ K K' : OpenSubgroup _, ∀ k ∈ K, ∀ k' ∈ K', pairWeil S T a b ((1, k), 1, k') f = f := by
  let j : _ →ₜ* G E s × G E s' := .prodMap (.inr ..) (.inr ..)
  obtain ⟨K, K', level⟩ := NonarchimedeanGroup.prod_subset
    ((char_eventually_eq_one (.comp (.coprod (b⁻¹.val.toMonoidHom.comp G.det)
        (a.val.toMonoidHom.comp G.det)) j.toMonoidHom) (by
      simp only [InvMemClass.coe_inv, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_comp,
        MonoidHom.coe_ofClass, Function.comp_def, MonoidHom.coprod_apply]
      fun_prop)).and
    ((G.continuous_onHom.comp j.continuous_toFun).snd.tendsto' _ _ (by
    simp) (Space.eventually_omega_eq_self hf)))
  use K, K'
  simp_all [pairWeil_apply, pairChar, j, ← G.onHom_fin, Set.subset_def]

end GRH
