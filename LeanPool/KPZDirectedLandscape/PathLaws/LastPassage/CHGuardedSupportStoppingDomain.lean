/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHStoppingWindowHalfInsets
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonStoppedGibbsConditional

/-! # CH guarded support stopping domain -/

@[expose] public section

open Set MeasureTheory

namespace PathLaws.DL

/-- Restriction of the full lower row to the support interval, as in
Corwin–Hammond Definition 5.4 and `rescaledMelonLowerRow`. -/
def chSupportLowerPath {N k : ℕ} {T U V : ℝ} (hk : k < N + 1)
    (hU : U ≤ -(T + 2)) (hV : T + 2 ≤ V)
    (X : Fin (N + 1) → C(Icc U V, ℝ)) : C(Icc (-(T + 2)) (T + 2), ℝ) :=
  (X (rescaledMelonLowerRow hk).val).comp
    ⟨fun t => ⟨t.val, hU.trans t.property.1, t.property.2.trans hV⟩, by fun_prop⟩

/-- The accepted extremal tilted-support left selection, clamped to the outer
half-unit inset. Equality with the source's derivative-threshold endpoint in
Corwin–Hammond Definition 5.4 remains a separate open verification. -/
noncomputable def chGuardedSupportLeft {N k : ℕ} {T U V : ℝ}
    (hT : 0 < T) (hk : k < N + 1) (hU : U ≤ -(T + 2)) (hV : T + 2 ≤ V)
    (M : ℝ) (X : Fin (N + 1) → C(Icc U V, ℝ)) : ℝ :=
  min (leftSupport (show -(T + 2) ≤ T + 2 by linarith)
    (chSupportLowerPath hk hU hV X) (4 * M) : ℝ) (-(T + 2) + 1 / 2)

/-- The accepted extremal tilted-support right selection, clamped to the outer
half-unit inset. Equality with the source's derivative-threshold endpoint in
Corwin–Hammond Definition 5.4 remains a separate open verification. -/
noncomputable def chGuardedSupportRight {N k : ℕ} {T U V : ℝ}
    (hT : 0 < T) (hk : k < N + 1) (hU : U ≤ -(T + 2)) (hV : T + 2 ≤ V)
    (M : ℝ) (X : Fin (N + 1) → C(Icc U V, ℝ)) : ℝ :=
  max (rightSupport (show -(T + 2) ≤ T + 2 by linarith)
    (chSupportLowerPath hk hU hV X) (4 * M) : ℝ) (T + 2 - 1 / 2)

/-- For every input, support-point membership places the two raw selections in
`[-A,A]`, where `A = T + 2`; the outward half-unit clamps then give strict
interiority and endpoint separation for both the clamped pair and its inward
unit shift. The event-conditioned inset estimate is established separately by
`chGuardedSupport_event`. -/
theorem chGuardedSupport_guards {N k : ℕ} {T U V : ℝ}
    (hT : 0 < T) (hk : k < N + 1) (hU : U < -(T + 2)) (hV : T + 2 < V)
    (M : ℝ) (X : Fin (N + 1) → C(Icc U V, ℝ)) :
    let l := chGuardedSupportLeft hT hk hU.le hV.le M X
    let r := chGuardedSupportRight hT hk hU.le hV.le M X
    (U < l ∧ l < r ∧ r < V) ∧ (U < l + 1 ∧ l + 1 < r - 1 ∧ r - 1 < V) := by
  -- Membership of support points and the clamps bound each endpoint.
  have hl := (leftSupport (show -(T + 2) ≤ T + 2 by linarith)
    (chSupportLowerPath hk hU.le hV.le X) (4 * M)).property
  have hr := (rightSupport (show -(T + 2) ≤ T + 2 by linarith)
    (chSupportLowerPath hk hU.le hV.le X) (4 * M)).property
  dsimp [chGuardedSupportLeft, chGuardedSupportRight]
  have hll : -(T + 2) ≤ min (↑(leftSupport (show -(T + 2) ≤ T + 2 by linarith)
      (chSupportLowerPath hk hU.le hV.le X) (4 * M)) : ℝ) (-(T + 2) + 1 / 2) := le_min hl.1 (by
        linarith)
  have hrr : max (↑(rightSupport (show -(T + 2) ≤ T + 2 by linarith)
      (chSupportLowerPath hk hU.le hV.le X) (4 * M)) : ℝ) (T + 2 - 1 / 2) ≤ T + 2 := max_le hr.2 (by
        linarith)
  have hli := min_le_right (↑(leftSupport (show -(T + 2) ≤ T + 2 by linarith)
      (chSupportLowerPath hk hU.le hV.le X) (4 * M)) : ℝ) (-(T + 2) + 1 / 2)
  have hri := le_max_right (↑(rightSupport (show -(T + 2) ≤ T + 2 by linarith)
      (chSupportLowerPath hk hU.le hV.le X) (4 * M)) : ℝ) (T + 2 - 1 / 2)
  exact ⟨⟨by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith⟩⟩

/-- On the lower-row consequences of Corwin–Hammond (29), the imported
half-inset result `ch_support_windows_separated_for_regularization_at_add_two`
deactivates the clamps and gives containment of the shifted accepted extremal
tilted-support window. Equality of these selections with the source's
derivative-threshold endpoints remains a separate open verification. -/
theorem chGuardedSupport_event {N k : ℕ} {T U V M : ℝ}
    (hT : 0 < T) (hM : 0 < M) (hk : k < N + 1)
    (hU : U ≤ -(T + 2)) (hV : T + 2 ≤ V)
    (X : Fin (N + 1) → C(Icc U V, ℝ))
    (hupper : ∀ t, chSupportLowerPath hk hU hV X t ≤ M)
    (ha : -M ≤ chSupportLowerPath hk hU hV X ⟨-(T + 2), le_rfl, by linarith⟩)
    (hb : -M ≤ chSupportLowerPath hk hU hV X ⟨T + 2, by linarith, le_rfl⟩) :
    chGuardedSupportLeft hT hk hU hV M X =
      (leftSupport (show -(T + 2) ≤ T + 2 by linarith) (chSupportLowerPath hk hU hV X) (4 * M) : ℝ)
        ∧
    chGuardedSupportRight hT hk hU hV M X =
      (rightSupport (show -(T + 2) ≤ T + 2 by linarith) (chSupportLowerPath hk hU hV X) (4 * M) : ℝ)
        ∧
    Icc (-T) T ⊆ Icc (chGuardedSupportLeft hT hk hU hV M X + 1)
      (chGuardedSupportRight hT hk hU hV M X - 1) := by
  -- The accepted half-unit insets make both clamps equalities.
  have h := ch_support_windows_separated_for_regularization_at_add_two hT hM
    (chSupportLowerPath hk hU hV X) hupper ha hb
  have hl : chGuardedSupportLeft hT hk hU hV M X = _ := min_eq_left h.1.2
  have hr : chGuardedSupportRight hT hk hU hV M X = _ := max_eq_left h.2.1.1
  refine ⟨hl, hr, ?_⟩
  rw [hl, hr]
  convert h.2.2.2 using 1; congr 1 <;> ring


/-- The endpoint tests for either the clamped support pair (`d = 0`) or its
inward shift (`d = 1`) are measurable from the exterior observation, which
retains `rescaledMelonLowerRow` in full (Corwin–Hammond Definition 2.4). -/
theorem chGuardedSupport_stopping_domain {N k : ℕ} {T U V : ℝ}
    (hT : 0 < T) (hk : k < N + 1) (hU : U ≤ -(T + 2)) (hV : T + 2 ≤ V)
    (M d l r : ℝ) :
    MeasurableSet[MeasurableSpace.comap
      (rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) U V l r) inferInstance]
      {X | chGuardedSupportLeft hT hk hU hV M X + d ≤ l ∧
        r ≤ chGuardedSupportRight hT hk hU hV M X - d} := by
  let O := rescaledMelonSubwindowObserve (rescaledMelonTopBlock N k) U V l r
  let m := MeasurableSpace.comap O inferInstance
  have ho : Measurable[m] O := measurable_iff_comap_le.mpr le_rfl
  -- Project the complete complementary lower row and restrict its path.
  have hrow : Measurable[m] (fun X => X (rescaledMelonLowerRow hk).val) := by
    have h := (measurable_pi_apply (rescaledMelonLowerRow hk)).comp (measurable_snd.comp ho)
    exact h
  have hpath : Measurable[m] (chSupportLowerPath hk hU hV) := by
    exact (ContinuousMap.continuous_precomp
      ⟨fun t : Icc (-(T + 2)) (T + 2) =>
        (⟨t.val, hU.trans t.property.1, t.property.2.trans hV⟩ : Icc U V), by
            fun_prop⟩).measurable.comp hrow
  -- The accepted Borel support selections and arithmetic give both tests.
  have hl : Measurable[m] (chGuardedSupportLeft hT hk hU hV M) :=
    ((measurable_leftSupport (show -(T + 2) ≤ T + 2 by linarith) (4 * M)).comp hpath).min
      measurable_const
  have hr : Measurable[m] (chGuardedSupportRight hT hk hU hV M) :=
    ((measurable_rightSupport (show -(T + 2) ≤ T + 2 by linarith) (4 * M)).comp hpath).max
      measurable_const
  exact (measurableSet_le (hl.add measurable_const) measurable_const).inter
    (measurableSet_le measurable_const (hr.sub measurable_const))


/-- On Corwin–Hammond event (29), ordering transfers the top-row upper bound to
row `k+1`; the imported half-inset result then deactivates the clamps and gives
containment of `[-T,T]` in the shifted accepted extremal tilted-support window.
Equality with the source's derivative-threshold endpoints remains a separate
open verification. -/
theorem chGuardedSupport_event29 {N k : ℕ} {T U V M : ℝ}
    (hT : 0 < T) (hM : 0 < M) (hk : k < N + 1)
    (hU : U ≤ -(T + 2)) (hV : T + 2 ≤ V)
    (X : Fin (N + 1) → C(Icc U V, ℝ))
    (horder : ∀ t : Icc (-(T + 2)) (T + 2),
      chSupportLowerPath hk hU hV X t ≤
        X ⟨0, by omega⟩ ⟨t.val, hU.trans t.property.1, t.property.2.trans hV⟩)
    (hupper : ∀ t : Icc (-(T + 2)) (T + 2),
      X ⟨0, by omega⟩ ⟨t.val, hU.trans t.property.1, t.property.2.trans hV⟩ ≤ M)
    (ha : -M ≤ chSupportLowerPath hk hU hV X ⟨-(T + 2), le_rfl, by linarith⟩)
    (hb : -M ≤ chSupportLowerPath hk hU hV X ⟨T + 2, by linarith, le_rfl⟩) :
    chGuardedSupportLeft hT hk hU hV M X =
      (leftSupport (show -(T + 2) ≤ T + 2 by linarith) (chSupportLowerPath hk hU hV X) (4 * M) : ℝ)
        ∧
    chGuardedSupportRight hT hk hU hV M X =
      (rightSupport (show -(T + 2) ≤ T + 2 by linarith) (chSupportLowerPath hk hU hV X) (4 * M) : ℝ)
        ∧
    Icc (-T) T ⊆ Icc (chGuardedSupportLeft hT hk hU hV M X + 1)
      (chGuardedSupportRight hT hk hU hV M X - 1) := by
  -- Ordering supplies precisely the lower-row upper bound used by the inset theorem.
  have hbarrier : ∀ t, chSupportLowerPath hk hU hV X t ≤ M :=
    fun t => (horder t).trans (hupper t)
  exact chGuardedSupport_event hT hM hk hU hV X hbarrier ha hb

end PathLaws.DL
