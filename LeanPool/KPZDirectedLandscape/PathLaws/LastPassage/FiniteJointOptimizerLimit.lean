/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteEndpointContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteIndexGap

/-! # Finite joint optimizer limit -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

/-- Joint limits of finite maximizing jump tuples remain maximizing (DOV L:close-not-dj). -/
theorem joint_optimizer_closed_limit {k : ℕ} {ι : Type*}
    (l : Filter ι) [l.NeBot] (f : ι → RowProfiles k) (g : RowProfiles k)
    (x : ι → TimeInterval) (xy : TimeInterval)
    (t : ∀ n, jumpSimplex k (x n)) (u : Fin k → ℝ)
    (hf : Filter.Tendsto f l (nhds g))
    (hx : Filter.Tendsto x l (nhds xy))
    (ht : Filter.Tendsto (fun n => (t n).val) l (nhds u))
    (hopt : ∀ n, pathLength (f n) (x n) (t n) = lastPassage (f n) (x n)) :
    ∃ hu : u ∈ jumpSimplex k xy,
      pathLength g xy ⟨u, hu⟩ = lastPassage g xy := by
  -- Closed endpoint bounds and weak ordering survive coordinatewise limits.
  have htcoord (i : Fin k) : Filter.Tendsto (fun n => (t n).val i) l (nhds (u i)) :=
    (continuous_apply i).tendsto u |>.comp ht
  have hx₁ : Filter.Tendsto (fun n => (x n).val.1) l (nhds xy.val.1) :=
    (continuous_fst.comp continuous_subtype_val).tendsto xy |>.comp hx
  have hx₂ : Filter.Tendsto (fun n => (x n).val.2) l (nhds xy.val.2) :=
    (continuous_snd.comp continuous_subtype_val).tendsto xy |>.comp hx
  have hu : u ∈ jumpSimplex k xy := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      exact le_of_tendsto_of_tendsto hx₁ (htcoord i) (Filter.Eventually.of_forall fun n => (t
        n).property.1.1 i)
    · intro i
      exact le_of_tendsto_of_tendsto (htcoord i) hx₂ (Filter.Eventually.of_forall fun n => (t
        n).property.1.2 i)
    · intro i j hij
      exact le_of_tendsto_of_tendsto (htcoord i) (htcoord j)
        (Filter.Eventually.of_forall fun n => (t n).property.2 hij)
  refine ⟨hu, ?_⟩
  -- Joint evaluation passes both endpoint terms and each gap to the limit.
  have heval (j : Fin (k + 1)) {v : ι → ℝ} {z : ℝ}
      (hv : Filter.Tendsto v l (nhds z)) :
      Filter.Tendsto (fun n => f n j (v n)) l (nhds (g j z)) :=
    (continuous_eval.tendsto (g j, z)).comp
      ((((continuous_apply j).tendsto g).comp hf).prodMk_nhds hv)
  have hgap : Filter.Tendsto (fun n => ∑ j : Fin k, gap (f n) j ((t n).val j)) l
      (nhds (∑ j : Fin k, gap g j (u j))) := by
    apply tendsto_finsetSum
    intro j _
    exact (heval j.succ (htcoord j)).sub (heval j.castSucc (htcoord j))
  have hlength := ((heval (Fin.last k) hx₂).sub (heval 0 hx₁)).sub hgap
  -- The endpoint-minus-gap formula identifies these limits with the optimal values.
  have hlp := continuous_lastPassage.tendsto (g, xy) |>.comp (hf.prodMk_nhds hx)
  have heq : (fun n => f n (Fin.last k) (x n).val.2 - f n 0 (x n).val.1 -
      ∑ j : Fin k, gap (f n) j ((t n).val j)) = fun n => lastPassage (f n) (x n) := by
    funext n
    change f n (Fin.last k) (x n).val.2 - f n 0 (x n).val.1 - gapSum (f n) (t n) = _
    rw [← pathLength_eq_endpoints_sub_gapSum_aux (f n) (x n) (t n)]
    exact hopt n
  rw [heq] at hlength
  rw [pathLength_eq_endpoints_sub_gapSum_aux]
  exact tendsto_nhds_unique hlength hlp

end PathLaws.DL

end
