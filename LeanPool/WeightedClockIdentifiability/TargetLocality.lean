/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.CycleAffinity
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! Target edge restriction of a supplied clique-minus-separator completion.
This module composes local Green-block equality with logarithmic affinity.
The full completion identity is an explicit prerequisite until the clique-tree
induction is available; this is not claimed as the full observation theorem. -/

@[expose] public section

namespace CXS6106n.TargetLocality
noncomputable section
variable {V C S ι : Type*} [DecidableEq V]
  [Fintype C] [Fintype S] [Fintype ι]

/-- Restrict the matrix to rows and columns from the same vertex set. -/
def principal (G : Matrix V V ℝ) (D : Finset V) : Matrix {v // v ∈ D} {v // v ∈ D} ℝ :=
  G.submatrix Subtype.val Subtype.val

/-- Insert the inverse principal block into the ambient matrix, with zeros outside the block. -/
def embedInverse (G : Matrix V V ℝ) (D : Finset V) : Matrix V V ℝ :=
  fun i j => if hi : i ∈ D then if hj : j ∈ D then (principal G D)⁻¹ ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

/-- Sum the embedded clique inverses and subtract the embedded separator inverses. -/
def completion (G : Matrix V V ℝ) (cliques : C → Finset V)
    (separators : S → Finset V) : Matrix V V ℝ :=
  (∑ c, embedInverse G (cliques c)) - ∑ s, embedInverse G (separators s)

/-- Entrywise agreement on the principal block indexed by the given vertex set. -/
def AgreeOn (G G' : Matrix V V ℝ) (D : Finset V) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, G i j = G' i j

omit [DecidableEq V] in
theorem AgreeOn.mono {G G' : Matrix V V ℝ} {D E : Finset V}
    (h : AgreeOn G G' D) (hsub : E ⊆ D) : AgreeOn G G' E := by
  intro i hi j hj
  exact h i (hsub hi) j (hsub hj)

omit [DecidableEq V] in
theorem principal_eq_of_agree {G G' : Matrix V V ℝ} {D : Finset V}
    (h : AgreeOn G G' D) : principal G D = principal G' D := by
  ext i j
  exact h i i.property j j.property

theorem embed_entry_eq_of_agree {G G' : Matrix V V ℝ} (D : Finset V) (i j : V)
    (h : i ∈ D → j ∈ D → AgreeOn G G' D) :
    embedInverse G D i j = embedInverse G' D i j := by
  unfold embedInverse
  split_ifs with hi hj
  · rw [principal_eq_of_agree (h hi hj)]
  all_goals rfl

/-- Only cliques containing both endpoints contribute. Separator information
is obtained from an incident measured clique containing that separator. -/
theorem target_entry_equal (G G' : Matrix V V ℝ)
    (cliques : C → Finset V) (separators : S → Finset V) (i j : V)
    (hc : ∀ c, i ∈ cliques c → j ∈ cliques c → AgreeOn G G' (cliques c))
    (hs : ∀ s, i ∈ separators s → j ∈ separators s →
      ∃ c, separators s ⊆ cliques c) :
    completion G cliques separators i j = completion G' cliques separators i j := by
  have hcl : ∀ c, embedInverse G (cliques c) i j = embedInverse G' (cliques c) i j := by
    intro c
    exact embed_entry_eq_of_agree _ _ _ (hc c)
  have hse : ∀ s, embedInverse G (separators s) i j = embedInverse G' (separators s) i j := by
    intro s
    apply embed_entry_eq_of_agree
    intro hi hj
    obtain ⟨c,hsub⟩ := hs s hi hj
    exact (hc c (hsub hi) (hsub hj)).mono hsub
  simp only [completion, Matrix.sub_apply, Matrix.sum_apply]
  simp_rw [hcl,hse]

/-- Conditional target identification against arbitrary compatible positive
models; physical existence and observation-to-block recovery are separate. -/
theorem conditional_cycle_affinity (G G' K K' : Matrix V V ℝ)
    (cliques : C → Finset V) (separators : S → Finset V)
    (hK : K = completion G cliques separators)
    (hK' : K' = completion G' cliques separators)
    (v : ι → V) (σ : Equiv.Perm ι) (k k' : V → V → ℝ) (z z' : V → ℝ)
    (hz : ∀ i, z (v i) ≠ 0) (hz' : ∀ i, z' (v i) ≠ 0)
    (hf : ∀ i, 0 < k (v i) (v (σ i))) (hr : ∀ i, 0 < k (v (σ i)) (v i))
    (hf' : ∀ i, 0 < k' (v i) (v (σ i))) (hr' : ∀ i, 0 < k' (v (σ i)) (v i))
    (hforward : ∀ i, k (v i) (v (σ i)) = -K (v (σ i)) (v i) / z (v i))
    (hreverse : ∀ i, k (v (σ i)) (v i) = -K (v i) (v (σ i)) / z (v (σ i)))
    (hforward' : ∀ i, k' (v i) (v (σ i)) = -K' (v (σ i)) (v i) / z' (v i))
    (hreverse' : ∀ i, k' (v (σ i)) (v i) = -K' (v i) (v (σ i)) / z' (v (σ i)))
    (hc : ∀ i c, v i ∈ cliques c → v (σ i) ∈ cliques c → AgreeOn G G' (cliques c))
    (hs : ∀ i s, v i ∈ separators s → v (σ i) ∈ separators s →
      ∃ c, separators s ⊆ cliques c) :
    CycleAffinity.affinity v σ k = CycleAffinity.affinity v σ k' := by
  have he : ∀ i, K (v i) (v (σ i)) = K' (v i) (v (σ i)) := by
    intro i
    rw [hK,hK']
    exact target_entry_equal G G' cliques separators _ _ (hc i) (hs i)
  have her : ∀ i, K (v (σ i)) (v i) = K' (v (σ i)) (v i) := by
    intro i
    rw [hK,hK']
    exact target_entry_equal G G' cliques separators _ _
      (fun c hi hj => hc i c hj hi) (fun s hi hj => hs i s hj hi)
  rw [CycleAffinity.precision_affinity v σ k K z hz hf hr hforward hreverse,
    CycleAffinity.precision_affinity v σ k' K' z' hz' hf' hr' hforward' hreverse']
  simp_rw [he,her]

end
end CXS6106n.TargetLocality
