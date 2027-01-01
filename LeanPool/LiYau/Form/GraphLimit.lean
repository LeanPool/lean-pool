/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Recovery

/-! # Weak and strong convergence in the graph norm via the resolvent -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] (h : D.IsDirichlet)
  {u v : F} {a b : ℕ → F}

include h

theorem weak_energy_limit (l : Tendsto (fun n => D.j (a n)) atTop (𝓝 (D.j u)))
    (e : ∃ C : ℝ, ∀ᶠ n in atTop, D.energy (a n) (a n) ≤ C)
    (k : Tendsto b atTop (𝓝 v)) :
    Tendsto (fun n => D.energy (b n) (a n)) atTop (𝓝 (D.energy v u)) := by
  obtain ⟨C,c⟩ := e
  obtain ⟨B,p⟩ := (l.norm.pow 2).isBoundedUnder_le.eventually_le
  let M := Real.sqrt (B+C)
  have bd : ∀ᶠ n in atTop, ‖a n‖ ≤ M := by
    filter_upwards [c,p] with n hn hm
    exact Real.le_sqrt_of_sq_le (by rw [h.graph]; exact add_le_add hm hn)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have t := h.tendsto_smooth v
  have z : Tendsto (fun r => ‖D.energy‖ * ‖v - h.smooth r (D.j v)‖ * M) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := v)).sub t).norm.const_mul ‖D.energy‖).mul_const M
  obtain ⟨r,hr,hz,hy⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((z.eventually (gt_mem_nhds (show 0 < ε/3 by positivity))).and
    (Metric.tendsto_nhds.mp (h.tendsto_yosida_inner v u) (ε/3) (by positivity)))).exists
  let w := h.smooth r (D.j v)
  have k' := (((k.sub (tendsto_const_nhds (x := w))).norm.const_mul ‖D.energy‖).mul_const M)
  have l' := (tendsto_const_nhds (x := h.yosida r (D.j v))).inner (𝕜 := ℝ) l
  filter_upwards [bd,k'.eventually (gt_mem_nhds hz),
    Metric.tendsto_nhds.mp l' (ε/3) (by positivity)] with n hn hk hl
  have g : dist (D.energy (b n) (a n)) (D.energy w (a n)) < ε/3 := by
    rw [dist_eq_norm,← show D.energy (b n - w) (a n) =
        D.energy (b n) (a n) - D.energy w (a n) by rw [map_sub]; rfl]
    exact (D.energy.le_opNorm₂ _ _).trans_lt
      ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_lt hk)
  have i : dist (D.energy w (a n)) (inner ℝ (h.yosida r (D.j v)) (D.j u)) < ε/3 := by
    unfold w
    rw [h.smooth_energy hr]
    exact hl
  exact (dist_triangle _ (D.energy w (a n)) _).trans_lt
    ((add_le_add le_rfl (dist_triangle _ (inner ℝ (h.yosida r (D.j v)) (D.j u)) _)).trans_lt
      (by linarith))

theorem graph_limit (l : Tendsto (fun n => D.j (a n)) atTop (𝓝 (D.j u)))
    (k : Tendsto b atTop (𝓝 u)) (e : ∀ n, D.energy (a n) (a n) ≤ D.energy (b n) (b n)) :
    Tendsto a atTop (𝓝 u) := by
  have c : Continuous (fun x => D.energy x x) := by fun_prop
  have m := (c.tendsto u).comp k
  obtain ⟨C,p⟩ := m.isBoundedUnder_le.eventually_le
  have t := h.weak_energy_limit l ⟨C,p.mono fun n hn => (e n).trans hn⟩
    (tendsto_const_nhds (x := u))
  have g : Tendsto (fun n => ‖D.j (a n) - D.j u‖^2 + D.energy (b n) (b n) -
      2 * D.energy u (a n) + D.energy u u) atTop (𝓝 0) := by
    have r := (((l.sub (tendsto_const_nhds (x := D.j u))).norm.pow 2).add m).sub (t.const_mul 2)
    convert r.add_const (D.energy u u) using 2
    all_goals simp
    ring
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [g.eventually (gt_mem_nhds (show 0 < ε^2 by positivity))] with n hn
  change ‖D.j (a n) - D.j u‖^2 + D.energy (b n) (b n) -
    2 * D.energy u (a n) + D.energy u u < ε ^ 2 at hn
  rw [dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [h.graph,map_sub,map_sub D.energy]
  change ‖D.j (a n) - D.j u‖^2 +
    (D.energy (a n) (a n-u) - D.energy u (a n-u)) < ε^2
  rw [map_sub,map_sub,h.symm (a n) u]
  linarith [e n]

end
end LiYau.FormData.IsDirichlet
