/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.PowerChain

/-! # Continuous initial representatives from a uniform derivative bound -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X : Type*} {U : Set X} {r a b B : ℝ} {k : ℕ}

theorem derivative_limit [TopologicalSpace X] {G : ℝ → X → ℝ} (p : 0 < r)
    (q : ∀ t ∈ Ioc 0 r, ∀ x ∈ U, ∃ d, HasDerivAt (fun s => G s x) d t ∧ |d| ≤ B)
    (hB : 0 ≤ B) (c : ∀ t > 0, ContinuousOn (G t) U)
    {s : ℕ → ℝ} (pos : ∀ n, 0 < s n) (lim : Tendsto s atTop (𝓝 0)) :
    ∃ v, ContinuousOn v U ∧ ∀ x ∈ U, Tendsto (fun n => G (s n) x) atTop (𝓝 (v x)) := by
  have H : UniformCauchySeqOn (fun n => G (s n)) atTop U := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε he
    have E := (lim.eventually (gt_mem_nhds p)).and
      ((lim.const_mul B).eventually (gt_mem_nhds (show B*0 < ε by simpa)))
    obtain ⟨N,hN⟩ := E.exists_forall_of_atTop
    have D (m n : ℕ) (hm : N ≤ m) (hn : N ≤ n) (x : X) (hx : x ∈ U)
        (l : s m < s n) : dist (G (s m) x) (G (s n) x) < ε := by
      have j (t : ℝ) (ht : t ∈ Icc (s m) (s n)) :=
        q t ⟨(pos m).trans_le ht.1,ht.2.trans (hN n hn).1.le⟩ x hx
      have a := one_sided_mvt (g:=fun t => G t x) l B (by
        intro t ht
        obtain ⟨d,h,b⟩ := j t ht
        exact ⟨d,h,(abs_le.mp b).2⟩)
      have b := one_sided_mvt (g:=fun t => -G t x) l B (by
        intro t ht
        obtain ⟨d,h,b⟩ := j t ht
        exact ⟨-d,h.neg,by linarith [(abs_le.mp b).1]⟩)
      have g : B*s n < ε := (hN n hn).2
      have i := mul_nonneg hB (pos m).le
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
    refine ⟨N,fun m hm n hn x hx => ?_⟩
    rcases lt_trichotomy (s m) (s n) with l|l|l
    · exact D m n hm hn x hx l
    · simpa [l] using he
    rw [dist_comm]
    exact D n m hn hm x hx l
  let v := fun x => limUnder atTop (fun n => G (s n) x)
  have L (x : X) (hx : x ∈ U) : Tendsto (fun n => G (s n) x) atTop (𝓝 (v x)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (H.cauchySeq hx))
  exact ⟨v,(H.tendstoUniformlyOn_of_tendsto L).continuousOn
    (Eventually.of_forall fun n => c _ (pos n)).frequently,L⟩

end
end LiYau.FormData
