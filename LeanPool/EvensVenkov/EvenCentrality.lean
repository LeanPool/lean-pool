/-
Copyright (c) 2026 Eonwoo Yoo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eonwoo Yoo
-/

-- Modified for Lean Pool from the upstream EvensVenkov development.

module

public import LeanPool.EvensVenkov.YonedaComparison
import Mathlib.Tactic.LinearCombination

/-! # Even cohomology classes are central -/

@[expose] public section

/- Slot operators on tensor powers of the standard resolution -/

namespace OMA.EV

open Function Finset
open scoped DirectSum

universe u

noncomputable section Slot

variable {k G : Type u} [CommRing k] [Group G] {Γ : Type*} [Group Γ] (t : Triv Γ G)
variable {ι : Type*} [Fintype ι] [LinearOrder ι] (π : Γ →* Equiv.Perm ι)

namespace Triv

/-- The signed tensor power of the standard resolution as a contractible target. -/
def tgt : CTarget k Γ (TP k ι (StdM k G)) :=
  (stdCx k G).tensorTarget π t.ρm (fun γ a => ρM_PM (t.φ γ) a) (fun γ => ρM_dM (t.φ γ))
    (fun γ => εM_ρM (t.φ γ))

/-- The comparison map from the standard resolution to its tensor power. -/
def Δ : StdM k G →ₗ[k] TP k ι (StdM k G) := t.lift (k := k) (t.tgt (k := k) π) (εM k G)

theorem Δ_equivariant (γ : Γ) :
    t.Δ (k := k) π ∘ₗ t.ρm γ = (t.tgt π).ρ γ ∘ₗ t.Δ π :=
  t.lift_equivariant (t.tgt π) (εM k G) γ

theorem D_Δ : (stdCx k G).D ∘ₗ t.Δ π = t.Δ π ∘ₗ dM k G :=
  t.D_lift (t.tgt π) (εM k G) (fun γ => εM_ρM (t.φ γ)) (stdCx k G).ε_d

theorem ε_Δ : (stdCx k G).εT ∘ₗ t.Δ π = εM k G :=
  t.ε_lift (t.tgt π) (εM k G) (fun γ => εM_ρM (t.φ γ))

/-- A cocycle of the tensor power pulls back to an invariant cocycle. -/
theorem cocycle_Δ (Ψ : TP k ι (StdM k G) →ₗ[k] k) (hΨD : Ψ ∘ₗ (stdCx k G).D = 0)
    (hΨ : ∀ γ, Ψ ∘ₗ (t.tgt π).ρ γ = Ψ) :
    (∀ γ, (Ψ ∘ₗ t.Δ π) ∘ₗ t.ρm γ = Ψ ∘ₗ t.Δ π) ∧ (Ψ ∘ₗ t.Δ π) ∘ₗ dM k G = 0 := by
  constructor
  · intro γ
    rw [LinearMap.comp_assoc, t.Δ_equivariant, ← LinearMap.comp_assoc, hΨ]
  · rw [LinearMap.comp_assoc, ← t.D_Δ, ← LinearMap.comp_assoc, hΨD, LinearMap.zero_comp]

/-- Applying the chain endomorphism lifting a cocycle to one fixed slot of the comparison map
agrees, on cocycles and up to coboundaries, with applying it before the comparison map. -/
theorem slot_cobound (Δ' : StdM k G →ₗ[k] TP k ι (StdM k G))
    (hΔ'eq : ∀ γ, Δ' ∘ₗ t.ρm γ = (t.tgt π).ρ γ ∘ₗ Δ')
    (hΔ'D : (stdCx k G).D ∘ₗ Δ' = Δ' ∘ₗ dM k G) (hΔ'ε : (stdCx k G).εT ∘ₗ Δ' = εM k G)
    (j : ι) (hj : ∀ γ, π γ j = j) (c : StdM k G →ₗ[k] k)
    (hinv : ∀ γ, c ∘ₗ t.ρm γ = c) (hcoc : c ∘ₗ dM k G = 0)
    (hD : ParCx.slot j (t.lf c) * (stdCx k G).D = (stdCx k G).D * ParCx.slot j (t.lf c))
    (heq : ∀ γ, (t.tgt π).ρ γ * ParCx.slot j (t.lf c) = ParCx.slot j (t.lf c) * (t.tgt π).ρ γ)
    (Ψ : TP k ι (StdM k G) →ₗ[k] k) (hΨD : Ψ ∘ₗ (stdCx k G).D = 0)
    (hΨ : ∀ γ, Ψ ∘ₗ (t.tgt π).ρ γ = Ψ) :
    ∃ w : StdM k G →ₗ[k] k, (∀ γ, w ∘ₗ t.ρm γ = w) ∧
      Ψ ∘ₗ ParCx.slot j (t.lf c) ∘ₗ Δ' = Ψ ∘ₗ Δ' ∘ₗ t.lf c + w ∘ₗ dM k G := by
  have hΔeq : ∀ γ x, Δ' (t.ρm γ x) = (t.tgt π).ρ γ (Δ' x) := fun γ x =>
    congrArg (fun F : StdM k G →ₗ[k] TP k ι (StdM k G) => F x) (hΔ'eq γ)
  have hΔD : ∀ x, (stdCx k G).D (Δ' x) = Δ' (dM k G x) := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] TP k ι (StdM k G) => F x) hΔ'D
  have hΔε : ∀ x, (stdCx k G).εT (Δ' x) = εM k G x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) hΔ'ε
  have hLeq : ∀ γ x, t.lf c (t.ρm γ x) = t.ρm γ (t.lf c x) := fun γ x =>
    congrArg (fun F : Module.End k (StdM k G) => F x) (t.lf_equivariant c γ)
  have hLd : ∀ x, dM k G (t.lf c x) = t.lf c (dM k G x) := fun x =>
    congrArg (fun F : Module.End k (StdM k G) => F x) (t.dM_lf c hinv hcoc)
  have hLε : ∀ x, εM k G (t.lf c x) = c x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) (t.εM_lf c hinv)
  have hD' : ∀ v, ParCx.slot j (t.lf c) ((stdCx k G).D v) =
      (stdCx k G).D (ParCx.slot j (t.lf c) v) := fun v =>
    congrArg (fun F : Module.End k (TP k ι (StdM k G)) => F v) hD
  have heq' : ∀ γ v, (t.tgt π).ρ γ (ParCx.slot j (t.lf c) v) =
      ParCx.slot j (t.lf c) ((t.tgt π).ρ γ v) := fun γ v =>
    congrArg (fun F : Module.End k (TP k ι (StdM k G)) => F v) (heq γ)
  have hpract : ∀ γ v, (stdCx k G).pr j ((t.tgt π).ρ γ v) = t.ρm γ ((stdCx k G).pr j v) :=
    fun γ v => congrArg (fun F : TP k ι (StdM k G) →ₗ[k] StdM k G => F v)
      ((stdCx k G).pr_act π t.ρm (fun γ a => ρM_PM (t.φ γ) a) (fun γ => εM_ρM (t.φ γ)) γ j
        (hj γ))
  have hprD : ∀ v, dM k G ((stdCx k G).pr j v) = (stdCx k G).pr j ((stdCx k G).D v) := fun v =>
    congrArg (fun F : TP k ι (StdM k G) →ₗ[k] StdM k G => F v) ((stdCx k G).pr_D j)
  have hεpr : ∀ v, εM k G ((stdCx k G).pr j v) = (stdCx k G).εT v := fun v =>
    congrArg (fun F : TP k ι (StdM k G) →ₗ[k] k => F v) ((stdCx k G).ε_pr j)
  have hεS : ∀ v, (stdCx k G).εT (ParCx.slot j (t.lf c) v) = c ((stdCx k G).pr j v) := by
    have h : (stdCx k G).εT ∘ₗ ParCx.slot j (t.lf c) = c ∘ₗ (stdCx k G).pr j := by
      rw [(stdCx k G).cochain_pr j c, ParCx.εT, ParCx.slot, ParCx.Phi_slot]
      congr 2
      exact t.εM_lf c hinv
    exact fun v => congrArg (fun F : TP k ι (StdM k G) →ₗ[k] k => F v) h
  -- the projection onto the slot composed with the comparison map is homotopic to the identity
  obtain ⟨u, hu, hcu⟩ := t.exists_cobound t.base ((stdCx k G).pr j ∘ₗ Δ' - LinearMap.id) 0
    (fun γ => LinearMap.ext fun x => by
      change (stdCx k G).pr j (Δ' (t.ρm γ x)) - t.ρm γ x =
        t.ρm γ ((stdCx k G).pr j (Δ' x) - x)
      rw [hΔeq, hpract, map_sub])
    (LinearMap.ext fun x => by
      change dM k G ((stdCx k G).pr j (Δ' x) - x) =
        (stdCx k G).pr j (Δ' (dM k G x)) - dM k G x
      rw [map_sub, hprD, hΔD])
    (fun γ => LinearMap.zero_comp _)
    (LinearMap.ext fun x => by
      change εM k G ((stdCx k G).pr j (Δ' x) - x) = 0
      rw [map_sub, hεpr, hΔε, sub_self])
    c hcoc hinv
  have hcu' : ∀ x, c ((stdCx k G).pr j (Δ' x)) - c x = u (dM k G x) := fun x => by
    have h := congrArg (fun F : StdM k G →ₗ[k] k => F x) hcu
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub] at h
    exact h
  obtain ⟨w, hw, hcw⟩ := t.exists_cobound (t.tgt π)
    (ParCx.slot j (t.lf c) ∘ₗ Δ' - Δ' ∘ₗ t.lf c) u
    (fun γ => LinearMap.ext fun x => by
      change ParCx.slot j (t.lf c) (Δ' (t.ρm γ x)) - Δ' (t.lf c (t.ρm γ x)) =
        (t.tgt π).ρ γ (ParCx.slot j (t.lf c) (Δ' x) - Δ' (t.lf c x))
      rw [hΔeq, ← heq', hLeq, hΔeq, map_sub])
    (LinearMap.ext fun x => by
      change (stdCx k G).D (ParCx.slot j (t.lf c) (Δ' x) - Δ' (t.lf c x)) =
        ParCx.slot j (t.lf c) (Δ' (dM k G x)) - Δ' (t.lf c (dM k G x))
      rw [map_sub, ← hD', hΔD, hΔD, hLd])
    hu
    (LinearMap.ext fun x => by
      change (stdCx k G).εT (ParCx.slot j (t.lf c) (Δ' x) - Δ' (t.lf c x)) =
        u (dM k G x)
      rw [map_sub, hεS, hΔε, hLε, hcu'])
    Ψ hΨD hΨ
  refine ⟨w, hw, ?_⟩
  rw [← hcw, LinearMap.comp_sub, add_sub_cancel]

end Triv

end Slot

end OMA.EV

/- Even classes are central: the Eckmann–Hilton argument on the square of the resolution -/

namespace OMA.EV

open CategoryTheory Abelian
open scoped DirectSum

universe u

noncomputable section Central

local instance centralHasExt (k' G' : Type u) [Field k'] [Group G'] :
    HasExt.{u} (Rep.{u} k' G') :=
  hasExt_of_enoughProjectives.{u} (Rep.{u} k' G')

namespace Triv

section Chain

variable {k G : Type u} [CommRing k] [Group G] {Γ : Type*} [Group Γ] (t : Triv Γ G)

theorem lf_comp_inv (c c' : StdM k G →ₗ[k] k) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (γ : Γ) :
    (c' ∘ₗ t.lf c) ∘ₗ t.ρm γ = c' ∘ₗ t.lf c := by
  have h : t.lf c ∘ₗ t.ρm γ = t.ρm γ ∘ₗ t.lf c := t.lf_equivariant c γ
  rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hinv']

theorem lf_comp_coc (c c' : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hcoc' : c' ∘ₗ dM k G = 0) :
    (c' ∘ₗ t.lf c) ∘ₗ dM k G = 0 := by
  have h : dM k G ∘ₗ t.lf c = t.lf c ∘ₗ dM k G := t.dM_lf c hinv hcoc
  rw [LinearMap.comp_assoc, ← h, ← LinearMap.comp_assoc, hcoc', LinearMap.zero_comp]

/-- The chain level form of the centrality of even classes. -/
theorem chain_comm (c c' : StdM k G →ₗ[k] k) (hinv : ∀ γ, c ∘ₗ t.ρm γ = c)
    (hcoc : c ∘ₗ dM k G = 0) (hinv' : ∀ γ, c' ∘ₗ t.ρm γ = c') (hcoc' : c' ∘ₗ dM k G = 0)
    (a : ℕ) (ha : Even a) (hdeg : ∀ m, m ≠ a → c ∘ₗ lofN k G m = 0) :
    ∃ w : StdM k G →ₗ[k] k, (∀ γ, w ∘ₗ t.ρm γ = w) ∧
      c' ∘ₗ t.lf c = c ∘ₗ t.lf c' + w ∘ₗ dM k G := by
  let π : Γ →* Equiv.Perm (Fin 2) := 1
  have ha0 : ((a : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).mpr ha
  have hLP : ∀ a', t.lf c * (stdCx k G).P a' = (stdCx k G).P a' * t.lf c := fun a' => by
    have h := t.lf_PM c a hdeg a'
    rw [ha0, add_zero] at h
    exact h
  have hLd : t.lf c * (stdCx k G).d = (stdCx k G).d * t.lf c := (t.dM_lf c hinv hcoc).symm
  have hLd' : t.lf c' * (stdCx k G).d = (stdCx k G).d * t.lf c' :=
    (t.dM_lf c' hinv' hcoc').symm
  have hD0 : ParCx.slot (0 : Fin 2) (t.lf c) * (stdCx k G).D =
      (stdCx k G).D * ParCx.slot (0 : Fin 2) (t.lf c) :=
    (stdCx k G).slot_D 0 (t.lf c) hLd (fun _ => (stdCx k G).κ_comm (t.lf c) hLP)
  have hD1 : ParCx.slot (1 : Fin 2) (t.lf c') * (stdCx k G).D =
      (stdCx k G).D * ParCx.slot (1 : Fin 2) (t.lf c') :=
    (stdCx k G).slot_D 1 (t.lf c') hLd' (fun ⟨l, hl⟩ => by
      exfalso
      have h1 := l.isLt
      have h2 : (1 : ℕ) < l.val := hl
      omega)
  have hact : ∀ γ, (t.tgt π).ρ γ = ParCx.dg (t.ρm γ) := fun γ => by
    change (stdCx k G).perm (π γ) * ParCx.dg (t.ρm γ) = _
    rw [show π γ = 1 from rfl, (stdCx k G).perm_one, one_mul]
  have heq0 : ∀ γ, (t.tgt π).ρ γ * ParCx.slot (0 : Fin 2) (t.lf c) =
      ParCx.slot (0 : Fin 2) (t.lf c) * (t.tgt π).ρ γ := fun γ => by
    rw [hact]
    exact ParCx.dg_slot 0 (t.lf c) (t.ρm γ) (t.lf_equivariant c γ).symm
  have heq1 : ∀ γ, (t.tgt π).ρ γ * ParCx.slot (1 : Fin 2) (t.lf c') =
      ParCx.slot (1 : Fin 2) (t.lf c') * (t.tgt π).ρ γ := fun γ => by
    rw [hact]
    exact ParCx.dg_slot 1 (t.lf c') (t.ρm γ) (t.lf_equivariant c' γ).symm
  have hεD : (stdCx k G).εT ∘ₗ (stdCx k G).D (ι := Fin 2) = 0 := (stdCx k G).εT_D
  have hερ : ∀ γ, (stdCx k G).εT ∘ₗ (t.tgt π).ρ γ = (stdCx k G).εT := (t.tgt π).ε_ρ
  have hcoc1 : ((stdCx k G).εT ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c')) ∘ₗ (stdCx k G).D = 0 := by
    have h : ParCx.slot (1 : Fin 2) (t.lf c') ∘ₗ (stdCx k G).D =
        (stdCx k G).D ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c') := hD1
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hεD, LinearMap.zero_comp]
  have hinv1 : ∀ γ, ((stdCx k G).εT ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c')) ∘ₗ (t.tgt π).ρ γ =
      (stdCx k G).εT ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c') := fun γ => by
    have h : ParCx.slot (1 : Fin 2) (t.lf c') ∘ₗ (t.tgt π).ρ γ =
        (t.tgt π).ρ γ ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c') := (heq1 γ).symm
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hερ]
  have hcoc0 : ((stdCx k G).εT ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c)) ∘ₗ (stdCx k G).D = 0 := by
    have h : ParCx.slot (0 : Fin 2) (t.lf c) ∘ₗ (stdCx k G).D =
        (stdCx k G).D ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c) := hD0
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hεD, LinearMap.zero_comp]
  have hinv0 : ∀ γ, ((stdCx k G).εT ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c)) ∘ₗ (t.tgt π).ρ γ =
      (stdCx k G).εT ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c) := fun γ => by
    have h : ParCx.slot (0 : Fin 2) (t.lf c) ∘ₗ (t.tgt π).ρ γ =
        (t.tgt π).ρ γ ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c) := (heq0 γ).symm
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hερ]
  obtain ⟨w₁, hw₁, e₁⟩ := t.slot_cobound π (t.Δ π) (t.Δ_equivariant π) (t.D_Δ π) (t.ε_Δ π) 0
    (fun _ => rfl) c hinv hcoc hD0 heq0
    ((stdCx k G).εT ∘ₗ ParCx.slot (1 : Fin 2) (t.lf c')) hcoc1 hinv1
  obtain ⟨w₂, hw₂, e₂⟩ := t.slot_cobound π (t.Δ π) (t.Δ_equivariant π) (t.D_Δ π) (t.ε_Δ π) 1
    (fun _ => rfl) c' hinv' hcoc' hD1 heq1
    (stdCx k G).εT hεD hερ
  obtain ⟨w₃, hw₃, e₃⟩ := t.slot_cobound π (t.Δ π) (t.Δ_equivariant π) (t.D_Δ π) (t.ε_Δ π) 1
    (fun _ => rfl) c' hinv' hcoc' hD1 heq1
    ((stdCx k G).εT ∘ₗ ParCx.slot (0 : Fin 2) (t.lf c)) hcoc0 hinv0
  obtain ⟨w₄, hw₄, e₄⟩ := t.slot_cobound π (t.Δ π) (t.Δ_equivariant π) (t.D_Δ π) (t.ε_Δ π) 0
    (fun _ => rfl) c hinv hcoc hD0 heq0
    (stdCx k G).εT hεD hερ
  have hΔε : ∀ x, (stdCx k G).εT (t.Δ π x) = εM k G x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) (t.ε_Δ π)
  have hLε : ∀ x, εM k G (t.lf c x) = c x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) (t.εM_lf c hinv)
  have hLε' : ∀ x, εM k G (t.lf c' x) = c' x := fun x =>
    congrArg (fun F : StdM k G →ₗ[k] k => F x) (t.εM_lf c' hinv')
  have hdL : ∀ x, dM k G (t.lf c x) = t.lf c (dM k G x) := fun x =>
    congrArg (fun F : Module.End k (StdM k G) => F x) (t.dM_lf c hinv hcoc)
  have hdL' : ∀ x, dM k G (t.lf c' x) = t.lf c' (dM k G x) := fun x =>
    congrArg (fun F : Module.End k (StdM k G) => F x) (t.dM_lf c' hinv' hcoc')
  have hcomm : ∀ v : TP k (Fin 2) (StdM k G),
      ParCx.slot (1 : Fin 2) (t.lf c') (ParCx.slot (0 : Fin 2) (t.lf c) v) =
        ParCx.slot (0 : Fin 2) (t.lf c) (ParCx.slot (1 : Fin 2) (t.lf c') v) := fun v =>
    congrArg (fun F : Module.End k (TP k (Fin 2) (StdM k G)) => F v)
      (ParCx.slot_comm (1 : Fin 2) 0 (by decide) (t.lf c') (t.lf c))
  refine ⟨w₄ ∘ₗ t.lf c' + w₃ - w₂ ∘ₗ t.lf c - w₁, fun γ => ?_, LinearMap.ext fun x => ?_⟩
  · rw [LinearMap.sub_comp, LinearMap.sub_comp, LinearMap.add_comp, t.lf_comp_inv c' w₄ hw₄,
      t.lf_comp_inv c w₂ hw₂, hw₃, hw₁]
  · have p₁ := congrArg (fun F : StdM k G →ₗ[k] k => F x) e₁
    have p₂ := congrArg (fun F : StdM k G →ₗ[k] k => F (t.lf c x)) e₂
    have p₃ := congrArg (fun F : StdM k G →ₗ[k] k => F x) e₃
    have p₄ := congrArg (fun F : StdM k G →ₗ[k] k => F (t.lf c' x)) e₄
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at p₁ p₂ p₃ p₄
    rw [hΔε, hLε', hdL] at p₂
    rw [hΔε, hLε, hdL'] at p₄
    rw [hcomm, p₃, p₄, p₂] at p₁
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply]
    linear_combination -p₁

end Chain

section Classes

variable {k G : Type u} [Field k] [Group G] {Γ : Type u} [Group Γ] (t : Triv Γ G)

/-- Classes of even degree commute with all classes. -/
theorem even_comm (hproj : ∀ n, Projective ((t.tower (k := k)).R n)) (a b : ℕ) (ha : Even a)
    (x : Ext (Rep.trivial k Γ k) (Rep.trivial k Γ k) a)
    (y : Ext (Rep.trivial k Γ k) (Rep.trivial k Γ k) b) :
    x.comp y rfl = y.comp x (Nat.add_comm b a) := by
  obtain ⟨c, hinv, hcoc, hdeg, rfl⟩ := t.cls_surjective hproj a x
  obtain ⟨c', hinv', hcoc', hdeg', rfl⟩ := t.cls_surjective hproj b y
  obtain ⟨w, hw, hcw⟩ := t.chain_comm c c' hinv hcoc hinv' hcoc' a ha hdeg
  rw [t.cls_comp a b (a + b) rfl c c' hinv hcoc hinv' hcoc' hdeg (t.lf_comp_inv c c' hinv')
      (t.lf_comp_coc c c' hinv hcoc hcoc'),
    t.cls_comp b a (a + b) (Nat.add_comm b a) c' c hinv' hcoc' hinv hcoc hdeg'
      (t.lf_comp_inv c' c hinv) (t.lf_comp_coc c' c hinv' hcoc' hcoc)]
  exact t.cls_congr (a + b) _ _ w _ _ _ _ hw hcw

end Classes

end Triv

end Central

end OMA.EV
