/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Core
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Tower.WidthBasic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Domain
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Pencil.Steps

/-! # Consequences of `Steps` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Pen

open HMat Filter

variable {S U : Finset ℕ} {D E : Set (HMat ℕ)} {u v w d : HMat ℕ}

section
variable {P : HMat ℕ → Prop}

/-- Walk from one width up to another. The step rule goes from the
middle to the end of a pencil progression; we can stay in the interval
for these endpoints. -/
theorem Domain.walk_between (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P u)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → u ≤ w+d → w+d+d ≤ v →
      P (w+d) → P (w+d+d)) : P v := by
  obtain ⟨q,hq,hl⟩ := h.lower hu
  apply Steps.walk (h.width hu) (h.width hv) hle hq base
  intro a d ha hon hs hd ha' hb hP
  have hw : a - d ∈ D :=
    h.upper hl (ha.sub (hs.width hon)) (sub_le_sub ha' hd)
  have hh := step (a-d) hw d hon hs
  rw [sub_add_cancel] at hh
  exact hh ha' hb hP

theorem Domain.walk (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P u)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P (w+d+d)) : P v :=
  h.walk_between hu hv hle base (fun w hw d hon hs _ _ => step w hw d hon hs)

theorem Domain.walk_down (h : Domain S D) (hu : u ∈ D) (hv : v ∈ D) (hle : u ≤ v)
    (base : P v)
    (step : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P w) : P u :=
  h.walk (P := fun a => P a → P u) hu hv hle _root_.id
    (fun _ hw _ hon hs ih hw' => ih (step _ (h.add_step hw hon hs) _ hon hs hw')) base

/-- Propagate from any starting point to the whole domain. -/
theorem Domain.propagate (h : Domain S D) (hu : u ∈ D) (base : P u)
    (up : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P (w+d+d))
    (down : ∀ w ∈ D, ∀ d : HMat ℕ, d.On S → d.Step → P (w+d) → P w) :
    ∀ v ∈ D, P v := by
  intro v hv
  obtain ⟨a,ha,hua,hva⟩ := h.exists_upper hu hv
  exact h.walk_down hv ha hva (h.walk hu ha hua base up) down

theorem Grid.propagate_hull (h : Grid S D) (base : ∀ w ∈ D, P w)
    (step : ∀ w ∈ Pen.hull S D, ∀ d : HMat ℕ,
      d.On S → d.Step → P (w+d) → P (w+d+d)) :
    ∀ w ∈ Pen.hull S D, P w := by
  intro w hw
  obtain ⟨u,hu,hle⟩ := hw.2
  exact h.hull.walk (h.subset_hull hu) hw hle (base u hu) step

end

variable {P : QMat ℕ ℕ}

end OAI.NumberTheory.BSD.RADCOM.Pen
