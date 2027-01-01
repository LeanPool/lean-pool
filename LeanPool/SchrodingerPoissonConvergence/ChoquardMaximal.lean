/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardContinuation
public import Mathlib.Topology.Compactness.CountablyCompact

/-! # The maximal continuation of a radial shooting state -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter
open scoped Topology
noncomputable section

/-- An actual solution on an open interval containing its starting time. -/
structure ChoquardShotInterval (x : ChoquardState) (t₀ : ℝ) where
  /-- Lower endpoint of the open logarithmic-time interval. -/
  left : ℝ
  /-- Upper endpoint of the open logarithmic-time interval. -/
  right : ℝ
  /-- Solution of the radial shooting system on the interval. -/
  path : ℝ → ChoquardState
  initialTime : t₀ ∈ Ioo left right
  initialState : path t₀ = x
  solves : ∀ t ∈ Ioo left right, HasDerivAt path (choquardField (path t)) t

namespace ChoquardShotInterval

variable {x : ChoquardState} {t₀ : ℝ}

/-- Open interval on which the local shot solves its initial value problem. -/
def domain (I : ChoquardShotInterval x t₀) : Set ℝ := Ioo I.left I.right

theorem agree (I J : ChoquardShotInterval x t₀) :
    EqOn I.path J.path (I.domain ∩ J.domain) :=
  choquard_unique_on (isOpen_Ioo.inter isOpen_Ioo)
    (((convex_Ioo I.left I.right).inter (convex_Ioo J.left J.right)).isPreconnected)
    ⟨I.initialTime, J.initialTime⟩ (fun t ht => I.solves t ht.1) (fun t ht => J.solves t ht.2)
    (I.initialState.trans J.initialState.symm)

/-- Glue an extension that starts at any interior point of the shot. -/
theorem extend_agrees (I : ChoquardShotInterval x t₀) {l r t : ℝ} {g : ℝ → ChoquardState}
    (ht : t ∈ I.domain) (htg : t ∈ Ioo l r) (heq : I.path t = g t)
    (hg : ∀ s ∈ Ioo l r, HasDerivAt g (choquardField (g s)) s) :
    ∃ J : ChoquardShotInterval x t₀, Ioo l r ⊆ J.domain ∧ EqOn J.path g (Ioo l r) := by
  have hD : I.domain ∪ Ioo l r = Ioo (min I.left l) (max I.right r) :=
    Ioo_union_Ioo' (htg.1.trans ht.2) (ht.1.trans htg.2)
  have hEq := choquard_unique_on (isOpen_Ioo.inter isOpen_Ioo)
    (((convex_Ioo I.left I.right).inter (convex_Ioo l r)).isPreconnected)
    (show t ∈ I.domain ∩ Ioo l r from ⟨ht, htg⟩)
    (fun s hs => I.solves s hs.1) (fun s hs => hg s hs.2) heq
  classical
  let f := I.domain.piecewise I.path g
  have hfI : EqOn f I.path I.domain := fun s hs => piecewise_eq_of_mem _ _ _ hs
  have hfG : EqOn f g (Ioo l r) := by
    intro s hs
    by_cases h : s ∈ I.domain
    · exact (hfI h).trans (hEq ⟨h, hs⟩)
    · exact piecewise_eq_of_notMem _ _ _ h
  have hdata : t₀ ∈ Ioo (min I.left l) (max I.right r) :=
    hD ▸ Or.inl I.initialTime
  refine ⟨⟨min I.left l, max I.right r, f, hdata, (hfI I.initialTime).trans I.initialState, ?_⟩,
    ?_, hfG⟩
  · intro s hs
    have hs' : s ∈ I.domain ∪ Ioo l r := hD.symm ▸ hs
    rcases hs' with hs' | hs'
    · have hn : ∀ᶠ a in 𝓝 s, f a = I.path a := by
        filter_upwards [show I.domain ∈ 𝓝 s from isOpen_Ioo.mem_nhds hs'] with a ha
        exact hfI ha
      rw [hfI hs']
      exact (I.solves s hs').congr_of_eventuallyEq hn
    · have hn : ∀ᶠ a in 𝓝 s, f a = g a := by
        filter_upwards [isOpen_Ioo.mem_nhds hs'] with a ha
        exact hfG ha
      rw [hfG hs']
      exact (hg s hs').congr_of_eventuallyEq hn
  · intro s hs
    change s ∈ Ioo (min I.left l) (max I.right r)
    rw [← hD]
    exact Or.inr hs

theorem extend (I : ChoquardShotInterval x t₀) {l r t : ℝ} {g : ℝ → ChoquardState}
    (ht : t ∈ I.domain) (htg : t ∈ Ioo l r) (heq : I.path t = g t)
    (hg : ∀ s ∈ Ioo l r, HasDerivAt g (choquardField (g s)) s) :
    ∃ J : ChoquardShotInterval x t₀, Ioo l r ⊆ J.domain := by
  obtain ⟨J, hJ, _⟩ := I.extend_agrees ht htg heq hg
  exact ⟨J, hJ⟩

end ChoquardShotInterval

/-- The entire domain on which an initialized shot admits continuation. -/
def choquardReachable (x : ChoquardState) (t₀ : ℝ) : Set ℝ :=
  ⋃ I : ChoquardShotInterval x t₀, I.domain

theorem choquard_reachable_isOpen (x : ChoquardState) (t₀ : ℝ) :
    IsOpen (choquardReachable x t₀) :=
  isOpen_iUnion (fun _ => isOpen_Ioo)

theorem choquard_reachable_initial (x : ChoquardState) (t₀ : ℝ) :
    t₀ ∈ choquardReachable x t₀ := by
  obtain ⟨g, hg₀, ε, hε, hg⟩ :=
    (choquard_field_smooth.contDiffAt
      (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  let I : ChoquardShotInterval x t₀ := ⟨t₀ - ε, t₀ + ε, g, ⟨by linarith, by linarith⟩, hg₀, hg⟩
  exact mem_iUnion.mpr ⟨I, I.initialTime⟩

theorem choquard_reachable_interval (x : ChoquardState) (t₀ : ℝ) :
    OrdConnected (choquardReachable x t₀) := by
  constructor
  intro a ha b hb t ht
  obtain ⟨I, hI⟩ := mem_iUnion.mp ha
  obtain ⟨J, hJ⟩ := mem_iUnion.mp hb
  have hmI := I.initialTime
  have hmJ := J.initialTime
  change I.left < a ∧ a < I.right at hI
  change J.left < b ∧ b < J.right at hJ
  rcases le_total t t₀ with h | h
  · exact mem_iUnion.mpr ⟨I, ⟨hI.1.trans_le ht.1, h.trans_lt hmI.2⟩⟩
  · exact mem_iUnion.mpr ⟨J, ⟨hmJ.1.trans_le h, ht.2.trans_lt hJ.2⟩⟩

/-- Glue the unique local continuations. The assigned value outside the
    open domain is unused by the shot or any of its derivatives. -/
def choquardMaximal (x : ChoquardState) (t₀ t : ℝ) : ChoquardState := by
  classical
  exact if h : t ∈ choquardReachable x t₀ then ((mem_iUnion.mp h).choose).path t else x

theorem choquard_maximal_agrees {x : ChoquardState} {t₀ : ℝ} (I : ChoquardShotInterval x t₀) :
    EqOn (choquardMaximal x t₀) I.path I.domain := by
  intro t ht
  have h : t ∈ choquardReachable x t₀ := mem_iUnion.mpr ⟨I, ht⟩
  rw [choquardMaximal, dite_eq_left h]
  exact ((mem_iUnion.mp h).choose.agree I) ⟨(mem_iUnion.mp h).choose_spec, ht⟩

/-- A local flow restarted at a reachable state agrees with the original
    maximal shot throughout its new interval. -/
theorem choquard_maximal_restart {x : ChoquardState} {t₀ l r t : ℝ}
    (ht : t ∈ choquardReachable x t₀) {g : ℝ → ChoquardState}
    (htg : t ∈ Ioo l r) (heq : choquardMaximal x t₀ t = g t)
    (hg : ∀ s ∈ Ioo l r, HasDerivAt g (choquardField (g s)) s) :
    Ioo l r ⊆ choquardReachable x t₀ ∧ EqOn (choquardMaximal x t₀) g (Ioo l r) := by
  obtain ⟨I, hI⟩ := mem_iUnion.mp ht
  obtain ⟨J, hJ, hG⟩ := I.extend_agrees hI htg
    ((choquard_maximal_agrees I hI).symm.trans heq) hg
  exact ⟨fun _ hs => mem_iUnion.mpr ⟨J, hJ hs⟩,
    fun _ hs => (choquard_maximal_agrees J (hJ hs)).trans (hG hs)⟩

theorem choquard_maximal_initial (x : ChoquardState) (t₀ : ℝ) :
    choquardMaximal x t₀ t₀ = x := by
  obtain ⟨I, ht⟩ := mem_iUnion.mp (choquard_reachable_initial x t₀)
  exact (choquard_maximal_agrees I ht).trans I.initialState

/-- On its entire open existence interval the glued path obeys the same
    differential equation as each of its local extensions. -/
theorem choquard_maximal_solves {x : ChoquardState} {t₀ t : ℝ}
    (ht : t ∈ choquardReachable x t₀) :
    HasDerivAt (choquardMaximal x t₀) (choquardField (choquardMaximal x t₀ t)) t := by
  obtain ⟨I, hI⟩ := mem_iUnion.mp ht
  have hneigh : I.domain ∈ 𝓝 t := isOpen_Ioo.mem_nhds hI
  have hEq : choquardMaximal x t₀ =ᶠ[𝓝 t] I.path := by
    filter_upwards [hneigh] with a ha
    exact choquard_maximal_agrees I ha
  rw [choquard_maximal_agrees I hI]
  exact (I.solves t hI).congr_of_eventuallyEq hEq

/-- If states along an approach to a finite time stay in a compact set,
    the same shot reaches that time. No bounded finite-time breakdown
    is possible for this polynomial vector field. -/
theorem choquard_reaches_of_compact_approach {x : ChoquardState} {t₀ b : ℝ}
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 b))
    (hreach : ∀ n, t n ∈ choquardReachable x t₀)
    {K : Set ChoquardState} (hK : IsCompact K)
    (hstate : ∀ n, choquardMaximal x t₀ (t n) ∈ K) :
    b ∈ choquardReachable x t₀ := by
  obtain ⟨y, _, φ, hφ, hlim⟩ := hK.isSeqCompact hstate
  obtain ⟨ε, hε, a, R, L, C, hR, h⟩ := IsPicardLindelof.of_contDiffAt_one
    (choquard_field_smooth.contDiffAt (x := y))
  have htend : Tendsto (t ∘ φ) atTop (𝓝 b) := ht.comp hφ.tendsto_atTop
  have htnear : ∀ᶠ n in atTop, t (φ n) ∈ Ioo (b - ε) (b + ε) :=
    htend.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hnear : ∀ᶠ n in atTop, choquardMaximal x t₀ (t (φ n)) ∈ Metric.closedBall y R :=
    hlim.eventually (Metric.closedBall_mem_nhds _ (by exact_mod_cast hR))
  obtain ⟨n, hn, hyn⟩ := (htnear.and hnear).exists
  let s := t (φ n)
  obtain ⟨I, hs⟩ := mem_iUnion.mp (hreach (φ n))
  obtain ⟨g, hg₀, hg⟩ := (h s).exists_eq_forall_mem_Icc_hasDerivWithinAt hyn
  have hg' (r : ℝ) (hr : r ∈ Ioo (s - ε) (s + ε)) :
      HasDerivAt g (choquardField (g r)) r :=
    (hg r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hEq : I.path s = g s := (choquard_maximal_agrees I hs).symm.trans hg₀.symm
  obtain ⟨J, hJ⟩ := I.extend hs ⟨by linarith, by linarith⟩ hEq hg'
  change s ∈ Ioo (b - ε) (b + ε) at hn
  exact mem_iUnion.mpr ⟨J, hJ ⟨by linarith only [hn.2], by linarith only [hn.1]⟩⟩

end
end C19SchrodingerPoisson
