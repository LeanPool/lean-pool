/-
Copyright (c) 2026 Yuka Ota. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuka Ota
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.DirichletForms.Resolvent.Existence

/-!
# Variational characterizations of the resolvent

The objective gap is exactly the squared shifted energy of the difference.
In particular, the scaled resolvent uniquely minimizes the proximal objective.
-/

@[expose] public section

namespace DirichletForms.SymmetricForm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The quadratic objective for the weak equation. -/
noncomputable def resolventObjective (E : SymmetricForm H) (α : ℝ) (f : H)
    (v : E.domain) : ℝ :=
  E.energyAlpha α v - 2 * inner ℝ f (v : H)

/-- The quadratic objective minimized by the scaled resolvent. -/
noncomputable def proximalObjective (E : SymmetricForm H) (α : ℝ) (f : H)
    (v : E.domain) : ℝ :=
  E.energy v + α * ‖(v : H) - f‖ ^ 2

/-- Completing the square for the ambient norm. -/
theorem proximalObjective_eq (E : SymmetricForm H) (α : ℝ) (f : H) (v : E.domain) :
    E.proximalObjective α f v = E.resolventObjective α (α • f) v + α * ‖f‖ ^ 2 := by
  unfold proximalObjective resolventObjective energyAlpha
  rw [norm_sub_sq_real, real_inner_comm f (v : H), real_inner_smul_left]
  ring

section PositiveShift

variable (E : SymmetricForm H) (α : ℝ) [Fact (0 < α)]

/-- The exact variational gap holds for any solution, without closedness. -/
theorem resolventObjective_gap (f : H) (u v : E.domain)
    (hu : E.IsResolventSolution α f u) :
    E.resolventObjective α f v = E.resolventObjective α f u + E.energyAlpha α (v - u) := by
  let a := E.ofDomainAlpha α u
  let b := E.ofDomainAlpha α v
  have hab : inner ℝ a b = inner ℝ f (v : H) := by
    change inner ℝ (E.ofDomainAlpha α u) (E.ofDomainAlpha α v) = _
    rw [E.energyAlpha_inner, E.toDomainAlpha_ofDomainAlpha, E.toDomainAlpha_ofDomainAlpha]
    exact hu v
  have haa : E.energyAlpha α u = inner ℝ f (u : H) := by
    rw [← E.shifted_alpha_self]
    exact hu u
  have ha : ‖a‖ ^ 2 = E.energyAlpha α u := by
    change ‖E.ofDomainAlpha α u‖ ^ 2 = _
    rw [E.energyAlpha_norm_sq, E.toDomainAlpha_ofDomainAlpha]
  have hb : ‖b‖ ^ 2 = E.energyAlpha α v := by
    change ‖E.ofDomainAlpha α v‖ ^ 2 = _
    rw [E.energyAlpha_norm_sq, E.toDomainAlpha_ofDomainAlpha]
  have hd : ‖b - a‖ ^ 2 = E.energyAlpha α (v - u) := by
    change ‖E.ofDomainAlpha α v - E.ofDomainAlpha α u‖ ^ 2 = _
    rw [E.energyAlpha_norm_sq, E.toDomainAlpha_sub,
      E.toDomainAlpha_ofDomainAlpha, E.toDomainAlpha_ofDomainAlpha]
  have h := norm_sub_sq_real b a
  rw [real_inner_comm a b, hab, ha, hb, hd] at h
  unfold resolventObjective
  linarith only [h, haa]

/-- A solution minimizes the quadratic objective. -/
theorem resolventObjective_min (f : H) (u v : E.domain)
    (hu : E.IsResolventSolution α f u) :
    E.resolventObjective α f u ≤ E.resolventObjective α f v := by
  rw [E.resolventObjective_gap α f u v hu]
  exact le_add_of_nonneg_right (E.energyAlpha_nonneg (Fact.out : 0 < α).le _)

/-- Equality of objective values forces equality of the two domain elements. -/
theorem eq_of_resolventObjective_eq (f : H) (u v : E.domain)
    (hu : E.IsResolventSolution α f u)
    (he : E.resolventObjective α f v = E.resolventObjective α f u) : v = u := by
  have hg := E.resolventObjective_gap α f u v hu
  have hz : E.energyAlpha α (v - u) = 0 := by linarith only [hg, he]
  have hsq : ‖E.ofDomainAlpha α (v - u)‖ ^ 2 = 0 := by
    rw [E.energyAlpha_norm_sq, E.toDomainAlpha_ofDomainAlpha, hz]
  have hn : ‖E.ofDomainAlpha α (v - u)‖ = 0 := by
    nlinarith only [hsq, norm_nonneg (E.ofDomainAlpha α (v - u))]
  have heq : E.ofDomainAlpha α (v - u) = 0 := norm_eq_zero.mp hn
  have hd := congrArg (E.toDomainAlpha α) heq
  change v - u = 0 at hd
  exact sub_eq_zero.mp hd

/-- The weak solution is the unique global minimizer. -/
theorem existsUnique_resolventObjective_minimizer (hc : E.IsClosed) (f : H) :
    ∃! u : E.domain, ∀ v : E.domain,
      E.resolventObjective α f u ≤ E.resolventObjective α f v := by
  let u := E.resolvent α hc f
  have hu : E.IsResolventSolution α f u := E.resolvent_isSolution α hc f
  refine ⟨u, fun v => E.resolventObjective_min α f u v hu, ?_⟩
  intro v hv
  exact E.eq_of_resolventObjective_eq α f u v hu
    (le_antisymm (hv u) (E.resolventObjective_min α f u v hu))

/-- The scaled resolvent Jα = α Gα, regarded as a domain element. -/
noncomputable def scaledResolvent (hc : E.IsClosed) (f : H) : E.domain :=
  E.resolvent α hc (α • f)

theorem scaledResolvent_isSolution (hc : E.IsClosed) (f : H) :
    E.IsResolventSolution α (α • f) (E.scaledResolvent α hc f) :=
  E.resolvent_isSolution α hc (α • f)

/-- The scaled resolvent is indeed α times the resolvent. -/
theorem scaledResolvent_coe (hc : E.IsClosed) (f : H) :
    (E.scaledResolvent α hc f : H) = α • E.resolventMap α hc f := by
  change (E.resolvent α hc (α • f) : H) = _
  rw [← E.resolventMap_apply, map_smul]

/-- The exact proximal objective gap. -/
theorem proximalObjective_gap (hc : E.IsClosed) (f : H) (v : E.domain) :
    E.proximalObjective α f v =
      E.proximalObjective α f (E.scaledResolvent α hc f) +
        E.energyAlpha α (v - E.scaledResolvent α hc f) := by
  simp only [E.proximalObjective_eq]
  rw [E.resolventObjective_gap α (α • f) (E.scaledResolvent α hc f) v
      (E.scaledResolvent_isSolution α hc f)]
  ring

/-- Jα minimizes E(v,v) + α‖v-f‖². -/
theorem proximalObjective_min (hc : E.IsClosed) (f : H) (v : E.domain) :
    E.proximalObjective α f (E.scaledResolvent α hc f) ≤ E.proximalObjective α f v := by
  rw [E.proximalObjective_gap α hc f v]
  exact le_add_of_nonneg_right (E.energyAlpha_nonneg (Fact.out : 0 < α).le _)

/-- Any competitor with the same objective value is Jα. -/
theorem eq_scaledResolvent_of_proximalObjective_eq (hc : E.IsClosed) (f : H)
    (v : E.domain)
    (h : E.proximalObjective α f v = E.proximalObjective α f (E.scaledResolvent α hc f)) :
    v = E.scaledResolvent α hc f := by
  have he := h
  simp only [E.proximalObjective_eq] at he
  apply E.eq_of_resolventObjective_eq α (α • f) (E.scaledResolvent α hc f) v
    (E.scaledResolvent_isSolution α hc f)
  linarith only [he]

/-- The scaled resolvent uniquely minimizes the proximal objective. -/
theorem existsUnique_proximalObjective_minimizer (hc : E.IsClosed) (f : H) :
    ∃! u : E.domain, ∀ v : E.domain,
      E.proximalObjective α f u ≤ E.proximalObjective α f v := by
  refine ⟨E.scaledResolvent α hc f, E.proximalObjective_min α hc f, ?_⟩
  intro v hv
  exact E.eq_scaledResolvent_of_proximalObjective_eq α hc f v
    (le_antisymm (hv (E.scaledResolvent α hc f)) (E.proximalObjective_min α hc f v))

/-- The minimal value is the diagonal of the resolvent approximation to the form. -/
theorem proximalObjective_min_value (hc : E.IsClosed) (f : H) :
    E.proximalObjective α f (E.scaledResolvent α hc f) =
      α * inner ℝ (f - (E.scaledResolvent α hc f : H)) f := by
  let u := E.scaledResolvent α hc f
  change E.proximalObjective α f u = α * inner ℝ (f - (u : H)) f
  have hu : E.IsResolventSolution α (α • f) u := E.scaledResolvent_isSolution α hc f
  have he := hu u
  rw [E.shifted_alpha_self, real_inner_smul_left] at he
  rw [E.proximalObjective_eq]
  unfold resolventObjective
  rw [he, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm (u : H) f]
  ring

/-- The minimum is attained; no extended-real infimum is required here. -/
theorem isLeast_range_proximalObjective (hc : E.IsClosed) (f : H) :
    IsLeast (Set.range (E.proximalObjective α f))
      (α * inner ℝ (f - (E.scaledResolvent α hc f : H)) f) := by
  rw [← E.proximalObjective_min_value α hc f]
  refine ⟨⟨E.scaledResolvent α hc f, rfl⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact E.proximalObjective_min α hc f v

end PositiveShift

end DirichletForms.SymmetricForm
