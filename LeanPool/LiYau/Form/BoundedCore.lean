/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GraphLimit
public import LeanPool.LiYau.Form.GammaExtension

/-! # Uniformly bounded core approximations and weak convergence of squares -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

variable {u v : F} {a b : ℕ → F} {M : ℝ}

include h

theorem bounded_core_seq (hm : 0 < M) (hu : ∀ᵐ x ∂μ, |D.j u x| ≤ M) :
    ∃ f : ℕ → D.coreSpace, (∀ n x, |(f n).val x| ≤ M) ∧
      Tendsto (fun n => h.coreLift (f n)) atTop (𝓝 u) := by
  let φ := fun x : ℝ => min M (max (-M) x)
  have l : LipschitzWith 1 φ := by
    simpa [φ] using (LipschitzWith.const M).min ((LipschitzWith.const (-M)).max
      (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)))
  have j (x : ℝ) (hx : |x| ≤ M) : φ x = x := by
    simp only [φ,max_eq_right (abs_le.mp hx).1,min_eq_right (abs_le.mp hx).2]
  have z := j 0 (by simpa using hm.le)
  obtain ⟨g,p⟩ := h.coreLift_seq u
  choose w ew bw using fun n => h.normal_contraction φ z l (h.coreLift (g n))
  have e (n : ℕ) : ⇑(D.j (w n)) =ᵐ[μ] φ ∘ (g n).val :=
    (ew n).trans ((h.coreLift_ae (g n)).fun_comp φ)
  let f : ℕ → D.coreSpace := fun n =>
    ⟨⟨⟨φ ∘ (g n).val,l.continuous.comp (g n).val.continuous⟩,
      (g n).val.hasCompactSupport.comp_left z⟩,w n,e n⟩
  have r (n : ℕ) : h.coreLift (f n) = w n := h.rep_unique (h.coreLift_ae _) (e n)
  refine ⟨f,fun n x => abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩,?_⟩
  simp only [r]
  apply h.graph_limit _ p bw
  have q : l.compLp z (D.j u) = D.j u := by
    apply Lp.ext
    exact (l.coeFn_compLp z _).trans (hu.mono fun _ hx => j _ hx)
  have t := ((l.lipschitzWith_compLp z).continuous.tendsto (D.j u)).comp
    ((D.j.continuous.tendsto _).comp p)
  rw [q] at t
  exact t.congr' (Eventually.of_forall fun n =>
    Lp.ext ((l.coeFn_compLp z _).trans (ew n).symm))

theorem weak_square_limit (hm : 0 < M) (hu : ∀ᵐ x ∂μ, |D.j u x| ≤ M)
    (ha : ∀ n, ∀ᵐ x ∂μ, |D.j (a n) x| ≤ M)
    (l : Tendsto a atTop (𝓝 u)) (k : Tendsto b atTop (𝓝 v))
    {w : F} {s : ℕ → F} (hw : ∀ᵐ x ∂μ, D.j w x = (D.j u x) ^ 2)
    (hs : ∀ n, ∀ᵐ x ∂μ, D.j (s n) x = (D.j (a n) x) ^ 2) :
    Tendsto (fun n => D.energy (b n) (s n)) atTop (𝓝 (D.energy v w)) := by
  refine h.weak_energy_limit ?_ ?_ k
  · have t := (D.j.continuous.tendsto _).comp l
    have q : Tendsto (fun n => 2*M * ‖D.j (a n) - D.j u‖) atTop (𝓝 0) := by
      simpa using (t.sub (tendsto_const_nhds (x := D.j u))).norm.const_mul (2*M)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [q.eventually (gt_mem_nhds he)] with n hn
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hn
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hs n,hw,ha n,hu,Lp.coeFn_sub (D.j (s n)) (D.j w),
      Lp.coeFn_sub (D.j (a n)) (D.j u)] with x he' hf hx hy h1 h2
    rw [h1,h2,Pi.sub_apply,Pi.sub_apply,he',hf,sq_sub_sq,norm_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) (norm_nonneg _)
  have c : Continuous (fun x => (2*M) ^ 2 * D.energy x x) := by fun_prop
  obtain ⟨B,e⟩ := ((c.tendsto _).comp l).isBoundedUnder_le.eventually_le
  refine ⟨B,e.mono fun n hn => ?_⟩
  obtain ⟨y,ey,by'⟩ := h.bounded_square _ hm (ha n)
  rw [h.rep_unique (hs n) ey]
  exact by'.trans hn

end
end LiYau.FormData.IsDirichlet
