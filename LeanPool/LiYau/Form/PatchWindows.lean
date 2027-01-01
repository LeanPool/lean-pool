/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PatchSmooth

/-! # A common set of times for local approximation on every compact subset -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {a b c d t ε : ℝ} {U : Set X} {u : Lp ℝ 2 μ} {f : ℝ → F}

variable {I S : Set ℝ} {v : ℝ → X → ℝ}

/-- The approximation can depend on the compact set and time interval.
The good times are independent of both and of the choice of test function. -/
def PatchWindow (D : FormData μ F) (v : ℝ → X → ℝ) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, Measurable (v t) ∧ ∀ᵐ x ∂μ, 0 < v t x) ∧
  ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ K : Set X, IsCompact K →
    ∃ (U : Set X) (f : ℝ → F) (g : ℕ → ℝ → F), IsOpen U ∧ K ⊆ U ∧
      (∀ᶠ n in atTop, D.SmoothPatch (Icc a b) U (g n)) ∧
      ∀ t ∈ S, (∀ᵐ x ∂μ, x ∈ U → D.j (f t) x = v t x) ∧
        Tendsto (fun n => g n t) atTop (𝓝 (f t))

theorem Weak.patch_window [SecondCountableTopology X] [BorelSpace X]
    [ProperSpace X] [IsLocallyFiniteMeasure μ] (w : D.Weak I univ v)
    (p : Positive μ (I ×ˢ univ) v) (i : Icc c d ⊆ I) (z : X) :
    ∃ S ⊆ Ioo c d, (∀ᵐ t ∂volume, t ∈ Ioo c d → t ∈ S) ∧ D.PatchWindow v S := by
  have E (m : ℕ) := w.2 _ isCompact_Icc ordConnected_Icc i (ball z m) isOpen_ball
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (subset_univ _)
  choose f hf he using E
  choose r hr l using fun m => smooth_subsequence (hf m).1
  let S := {t | t ∈ Ioo c d ∧ (∀ᵐ x ∂μ, 0 < v t x) ∧ ∀ m : ℕ,
    (∀ᵐ x ∂μ, x ∈ ball z m → D.j (f m t) x = v t x) ∧
    Tendsto (fun n => smoothTime (f m) (kernel (r m n)) t) atTop (𝓝 (f m t))}
  refine ⟨S,fun _ h => h.1,?_,?_,?_⟩
  · filter_upwards [Measure.ae_ae_of_ae_prod p,ae_all_iff.mpr l,
      ae_all_iff.mpr (fun m => (hf m).2)] with t ht ht' ht'' ht0
    have hc := Ioo_subset_Icc_self ht0
    exact ⟨ht0,ht.mono fun _ hx => hx ⟨i hc,mem_univ _⟩,fun m => ⟨ht'' m hc,ht' m⟩⟩
  · intro t ht
    refine ⟨?_,ht.2.1⟩
    have m := w.1.comp (measurable_const (a := t) |>.prodMk (measurable_id (α := X)))
    convert m using 1
    ext x
    exact (indicator_of_mem (show (t,x) ∈ I ×ˢ (univ : Set X) from
      ⟨i (Ioo_subset_Icc_self ht.1),mem_univ _⟩) (fun q : ℝ × X => v q.1 q.2)).symm
  · intro a ha b hb ab K hk
    obtain ⟨R,k⟩ := hk.isBounded.subset_ball z
    obtain ⟨m,hm⟩ := exists_nat_gt R
    refine ⟨ball z m,f m,fun n => smoothTime (f m) (kernel (r m n)),isOpen_ball,
      k.trans (ball_subset_ball hm.le),?_,fun _ ht => ht.2.2 m⟩
    exact (hr m).tendsto_atTop.eventually ((hf m).smooth_patch (he m) (p.mono fun _ hx hy =>
      (hx ⟨i hy.1,mem_univ _⟩).le) ha.1.1 hb.1.2)
end
end LiYau.FormData
