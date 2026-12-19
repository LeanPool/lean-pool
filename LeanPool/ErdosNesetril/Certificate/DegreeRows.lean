/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.Canonical
public import LeanPool.ErdosNesetril.Certificate.Degree

/-! The pattern coefficients of Lemma 3.4(ii), with a separate term for
each labelled extension of the chosen representative. -/

@[expose] public section

namespace EN.Certificate

open scoped BigOperators

/-- The number of positions in the reduced pattern. -/
def size (K : Pattern) : ℕ :=
  K.val.1.val + 2 + ∑ i, (K.data.leaves i).val

/-- The indices of active extensions in the degree identity at i. -/
abbrev Signatures (K : Pattern) (i : K.Active) :=
  {sig : K.Active → Bool // sig i = true}

theorem leaf_add_fits (K : Pattern) (hK : size K ≤ 6) (i j : K.Active) :
    addLeaf (fun p => (K.data.leaves p).val) i j < 6 := by
  have hj : (K.data.leaves j).val ≤ ∑ p, (K.data.leaves p).val :=
    Finset.single_le_sum (f := fun p => (K.data.leaves p).val)
      (fun p _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold size at hK
  simp only [addLeaf]
  split <;> omega

/-- The pattern data obtained by attaching another leaf to an active vertex. -/
abbrev leafExtensionData (K : Pattern) (hK : size K ≤ 6) (i : K.Active) :
    LabelledPattern (K.val.1.val + 2) :=
  { K.data with leaves := fun j => ⟨_, leaf_add_fits K hK i j⟩ }

theorem leafExtensionData_size (K : Pattern) (hK : size K ≤ 6) (i : K.Active) :
    K.val.1.val + 2 + ∑ j, ((leafExtensionData K hK i).leaves j).val ≤ 7 := by
  simp [addLeaf, Finset.sum_add_distrib]
  unfold size at hK
  omega

/-- The inactive extension attaches a new leaf to i and canonicalizes the result. -/
def leafExtension (K : Pattern) (hK : size K ≤ 6) (i : K.Active) : Pattern :=
  canonicalPattern (leafExtensionData K hK i) (leafExtensionData_size K hK i) K.property.2.1
    K.property.2.2.2.1 K.property.2.2.2.2.2.1

/-- The active size index after introducing one further active vertex. -/
abbrev extendedActiveSize (K : Pattern) (hK : size K ≤ 6) : Fin 6 :=
  ⟨K.val.1.val + 1, by unfold size at hK; omega⟩

/-- The pattern data obtained by adding an active vertex with the given adjacency signature. -/
abbrev activeExtensionData (K : Pattern) (hK : size K ≤ 6) (sig : K.Active → Bool) :
    LabelledPattern ((extendedActiveSize K hK).val + 2) :=
  ⟨Stability.encodeMask (extendAdj K.data.adjacent sig),
    extendMark K.data.firstMark, extendMark K.data.secondMark, Fin.snoc K.data.leaves 0⟩

private theorem activeExtensionData_adj (K : Pattern) (hK : size K ≤ 6) (sig : K.Active → Bool)
    (j k : Fin ((extendedActiveSize K hK).val + 2)) :
    (activeExtensionData K hK sig).adjacent j k = extendAdj K.data.adjacent sig j k := by
  apply Stability.encodeMask_correct
  · intro p q
    induction p using Fin.lastCases <;> induction q using Fin.lastCases <;>
      simp [extendAdj, adjacent_comm]
  · intro p
    induction p using Fin.lastCases <;> simp [extendAdj, LabelledPattern.adjacent]

theorem activeExtensionData_size (K : Pattern) (hK : size K ≤ 6) (sig : K.Active → Bool) :
    (extendedActiveSize K hK).val + 2 + ∑ j, ((activeExtensionData K hK sig).leaves j).val ≤ 7 := by
  unfold size at hK
  change K.val.1.val + 2 + 1 +
    (∑ j : Fin (K.val.1.val + 2 + 1), (Fin.snoc (α := fun _ => Fin 6) K.data.leaves 0 j).val) ≤ 7
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, add_zero]
  omega

theorem activeExtensionData_conn (K : Pattern) (hK : size K ≤ 6)
    (i : K.Active) (sig : Signatures K i) :
    (activeExtensionData K hK sig.val).activeConnected := by
  unfold LabelledPattern.activeConnected
  simp only [activeExtensionData_adj]
  exact Stability.connectedAdj_extend K.property.2.1 ⟨i, sig.property⟩

theorem activeExtensionData_edge (K : Pattern) (hK : size K ≤ 6)
    (sig : K.Active → Bool) (p : K.Active × K.Active)
    (hp : K.data.adjacent p.1 p.2 = true) :
    (activeExtensionData K hK sig).adjacent (extendMark p).1 (extendMark p).2 = true := by
  rw [activeExtensionData_adj]
  simpa [extendAdj, extendMark] using hp

/-- The active extension uses the supplied adjacency signature of the new position. -/
def activeExtension (K : Pattern) (hK : size K ≤ 6) (i : K.Active)
    (sig : Signatures K i) : Pattern :=
  canonicalPattern (activeExtensionData K hK sig.val) (activeExtensionData_size K hK sig.val)
    (activeExtensionData_conn K hK i sig)
    (activeExtensionData_edge K hK sig.val K.data.firstMark K.property.2.2.2.1)
    (activeExtensionData_edge K hK sig.val K.data.secondMark K.property.2.2.2.2.2.1)

/-- Lemma 3.4(ii) for precisely the canonical keys used in a degree row. -/
theorem tK_degree (K : Pattern) (hK : size K ≤ 6) (i : K.Active)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    tK K H w D =
      (∑ sig : Signatures K i, tK (activeExtension K hK i sig) H w D) +
      tK (leafExtension K hK i) H w D := by
  have hactive (sig : Signatures K i) :
      tK (activeExtension K hK i sig) H w D =
        density H w D (extendAdj K.data.adjacent sig.val)
          (extendMark K.data.firstMark) (extendMark K.data.secondMark)
          (Fin.snoc (fun j => (K.data.leaves j).val) 0) := by
    unfold activeExtension
    rw [density_canonical]
    have hAdj : (activeExtensionData K hK sig.val).adjacent = extendAdj K.data.adjacent sig.val :=
      funext fun j => funext fun k => activeExtensionData_adj K hK sig.val j k
    have hLeaves :
        (fun j => ((activeExtensionData K hK sig.val).leaves j).val) =
          Fin.snoc (fun j => (K.data.leaves j).val) 0 := by
      funext j
      induction j using Fin.lastCases <;> simp
    rw [hAdj, hLeaves]
  have hleaf :
      tK (leafExtension K hK i) H w D =
        density H w D K.data.adjacent K.data.firstMark K.data.secondMark
          (addLeaf (fun j => (K.data.leaves j).val) i) :=
    density_canonical H w D (leafExtensionData K hK i) (leafExtensionData_size K hK i)
      K.property.2.1 K.property.2.2.2.1 K.property.2.2.2.2.2.1
  simp_rw [hactive, hleaf, ← density_eq_tK]
  let active (sig : K.Active → Bool) :=
    density H w D (extendAdj K.data.adjacent sig)
      (extendMark K.data.firstMark) (extendMark K.data.secondMark)
      (Fin.snoc (fun j => (K.data.leaves j).val) 0)
  change _ = (∑ sig : Signatures K i, active sig.val) + _
  rw [← Finset.subtype_univ (fun sig : K.Active → Bool => sig i = true),
    Finset.sum_subtype_eq_sum_filter active]
  exact density_degree H w D K.data.adjacent K.data.firstMark K.data.secondMark
    (fun i => (K.data.leaves i).val) i (Nat.le_add_left 2 _) hD

end EN.Certificate
