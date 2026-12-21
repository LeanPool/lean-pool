/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # CH stopping domain support -/

@[expose] public section

open Set MeasureTheory

namespace PathLaws.DL

variable {a b : ℝ} (hab : a ≤ b)

/-- Extremal maximizers exist by compactness (Corwin–Hammond Definition 5.4). -/
theorem exists_extreme_max (hab : a ≤ b) (f : C(Icc a b, ℝ)) (c : ℝ) :
    ∃ l r : Icc a b,
      (∀ t, f t + c * (t : ℝ) ≤ f l + c * (l : ℝ)) ∧
      (∀ t, f t + c * (t : ℝ) ≤ f r + c * (r : ℝ)) ∧
      (∀ t, (∀ u, f u + c * (u : ℝ) ≤ f t + c * (t : ℝ)) →
        (l : ℝ) ≤ t ∧ (t : ℝ) ≤ r) := by
  -- Attain the tilted maximum on the nonempty compact interval.
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  let F : Icc a b → ℝ := fun t => f t + c * (t : ℝ)
  have hF : Continuous F := f.continuous.add (continuous_const.mul continuous_subtype_val)
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.continuousOn
  -- The maximum set is compact; minimize and maximize the coordinate on it.
  let S : Set (Icc a b) := {t | F t = F x}
  have hc : IsCompact S := (isClosed_eq hF continuous_const).isCompact
  have hn : S.Nonempty := ⟨x, rfl⟩
  obtain ⟨l, hl, hmin⟩ := hc.exists_isMinOn hn continuous_subtype_val.continuousOn
  obtain ⟨r, hr, hmax⟩ := hc.exists_isMaxOn hn continuous_subtype_val.continuousOn
  -- The extremal points inherit maximality and order every other maximizer.
  have htop (t) : F t ≤ F x := hx (mem_univ t)
  refine ⟨l, r, ?_, ?_, ?_⟩
  · intro t
    change F t ≤ F l
    rw [hl]; exact htop t
  · intro t
    change F t ≤ F r
    rw [hr]; exact htop t
  · intro t ht
    have he : t ∈ S := le_antisymm (htop t) (ht x)
    exact ⟨hmin he, hmax he⟩

/-- The earliest maximizing contact point for slope `K` (Corwin–Hammond Definition 5.4). -/
noncomputable def leftSupport (hab : a ≤ b) (f : C(Icc a b, ℝ)) (K : ℝ) : Icc a b :=
  Classical.choose (exists_extreme_max hab f (-K))

/-- The latest maximizing contact point for slope `-K` (Corwin–Hammond Definition 5.4). -/
noncomputable def rightSupport (hab : a ≤ b) (f : C(Icc a b, ℝ)) (K : ℝ) : Icc a b :=
  Classical.choose (Classical.choose_spec (exists_extreme_max hab f K))

/-- The two choices satisfy the maximizing and tie-breaking properties (Corwin–Hammond Definition 5.4). -/
theorem support_spec (f : C(Icc a b, ℝ)) (K : ℝ) :
    (∀ t, f t - K * (t : ℝ) ≤ f (leftSupport hab f K) - K * (leftSupport hab f K : ℝ)) ∧
    (∀ t, f t + K * (t : ℝ) ≤ f (rightSupport hab f K) + K * (rightSupport hab f K : ℝ)) ∧
    (∀ t, (∀ u, f u - K * (u : ℝ) ≤ f t - K * (t : ℝ)) →
      (leftSupport hab f K : ℝ) ≤ t) ∧
    (∀ t, (∀ u, f u + K * (u : ℝ) ≤ f t + K * (t : ℝ)) →
      (t : ℝ) ≤ rightSupport hab f K) := by
  -- Apply the least and greatest characterizations of the two maximum sets.
  have hl := Classical.choose_spec (Classical.choose_spec (exists_extreme_max hab f (-K)))
  have hr := Classical.choose_spec (Classical.choose_spec (exists_extreme_max hab f K))
  refine ⟨?_, hr.2.1, ?_, fun t ht => (hr.2.2 t ht).2⟩
  · intro t
    simpa only [leftSupport, neg_mul, ← sub_eq_add_neg] using hl.1 t
  · intro t ht
    apply (hl.2.2 t ?_).1
    intro u
    simpa only [neg_mul, ← sub_eq_add_neg] using ht u

 /-- The least and greatest maximizing contacts are unique (Corwin–Hammond Definition 5.4). -/
theorem support_unique (f : C(Icc a b, ℝ)) (K : ℝ)
    (l r : Icc a b)
    (hl : ∀ t, f t - K * (t : ℝ) ≤ f l - K * (l : ℝ))
    (hr : ∀ t, f t + K * (t : ℝ) ≤ f r + K * (r : ℝ))
    (hleast : ∀ t, (∀ u, f u - K * (u : ℝ) ≤ f t - K * (t : ℝ)) → (l : ℝ) ≤ t)
    (hgreatest : ∀ t, (∀ u, f u + K * (u : ℝ) ≤ f t + K * (t : ℝ)) → (t : ℝ) ≤ r) :
    l = leftSupport hab f K ∧ r = rightSupport hab f K := by
  -- Each candidate and chosen contact bound one another by their tie conventions.
  obtain ⟨hleft, hright, hmin, hmax⟩ := support_spec hab f K
  constructor <;> apply Subtype.ext <;> apply le_antisymm
  · exact hleast _ hleft
  · exact hmin l hl
  · exact hmax r hr
  · exact hgreatest _ hright

/-- The support lines dominate the barrier and the contacts are ordered (Corwin–Hammond Definition 5.4). -/
theorem support_lines_and_order (f : C(Icc a b, ℝ)) {K : ℝ} (hK : 0 < K) :
    (∀ t, f t ≤ f (leftSupport hab f K) + K * ((t : ℝ) - leftSupport hab f K)) ∧
    (∀ t, f t ≤ f (rightSupport hab f K) - K * ((t : ℝ) - rightSupport hab f K)) ∧
    (leftSupport hab f K : ℝ) ≤ rightSupport hab f K := by
  -- Rearrange the two maximum comparisons, then add the cross comparisons.
  obtain ⟨hl, hr, _, _⟩ := support_spec hab f K
  refine ⟨?_, ?_, ?_⟩
  · intro t; have h := hl t; nlinarith
  · intro t; have h := hr t; nlinarith
  · have h₁ := hl (rightSupport hab f K)
    have h₂ := hr (leftSupport hab f K)
    nlinarith

/-- Endpoint tests bound both insets (Corwin–Hammond Lemma 5.5). -/
theorem support_insets (f : C(Icc a b, ℝ)) {K M : ℝ} (hK : 0 < K)
    (hupper : ∀ t, f t ≤ M)
    (ha : -M ≤ f ⟨a, le_rfl, hab⟩) (hb : -M ≤ f ⟨b, hab, le_rfl⟩) :
    a ≤ leftSupport hab f K ∧ (leftSupport hab f K : ℝ) ≤ a + 2 * M / K ∧
    b - 2 * M / K ≤ rightSupport hab f K ∧ (rightSupport hab f K : ℝ) ≤ b := by
  -- Test each support inequality at its outer endpoint and use the height bounds.
  obtain ⟨hl, hr, _⟩ := support_lines_and_order hab f hK
  have hla := hl ⟨a, le_rfl, hab⟩
  have hrb := hr ⟨b, hab, le_rfl⟩
  have hfl := hupper (leftSupport hab f K)
  have hfr := hupper (rightSupport hab f K)
  refine ⟨(leftSupport hab f K).property.1, ?_, ?_, (rightSupport hab f K).property.2⟩
  · have : K * ((leftSupport hab f K : ℝ) - a) ≤ 2 * M := by dsimp at hla; nlinarith
    have hh : (leftSupport hab f K : ℝ) - a ≤ 2 * M / K := (le_div_iff₀ hK).2 (by nlinarith [this])
    linarith
  · have : K * (b - (rightSupport hab f K : ℝ)) ≤ 2 * M := by dsimp at hrb; nlinarith
    have hh : b - (rightSupport hab f K : ℝ) ≤ 2 * M / K := (le_div_iff₀ hK).2 (by nlinarith [this])
    linarith

/-- The graph of tilted maximizers is closed (Corwin–Hammond Definition 5.4). -/
theorem isClosed_support_maximizerGraph (c : ℝ) :
    IsClosed {p : C(Icc a b, ℝ) × Icc a b |
      ∀ t, p.1 t + c * (t : ℝ) ≤ p.1 p.2 + c * (p.2 : ℝ)} := by
  -- Intersect the closed comparison sets over all competitors.
  have he : {p : C(Icc a b, ℝ) × Icc a b |
      ∀ t, p.1 t + c * (t : ℝ) ≤ p.1 p.2 + c * (p.2 : ℝ)} =
      ⋂ t : Icc a b, {p | p.1 t + c * (t : ℝ) ≤ p.1 p.2 + c * (p.2 : ℝ)} := by
    ext p; simp
  rw [he]
  apply isClosed_iInter
  intro t
  exact isClosed_le (((continuous_eval_const t).comp continuous_fst).add continuous_const)
    ((continuous_fst.eval continuous_snd).add
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))

/-- The earliest support point is Borel in the boundary (Corwin–Hammond Definition 5.4). -/
theorem measurable_leftSupport (K : ℝ) :
    Measurable (fun f : C(Icc a b, ℝ) => (leftSupport hab f K : ℝ)) := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply measurable_of_Iic
  intro q
  -- The sublevel is the compact projection of maximizers lying to the left of q.
  have hc : IsClosed {p : C(Icc a b, ℝ) × Icc a b |
      (∀ t, p.1 t + (-K) * (t : ℝ) ≤ p.1 p.2 + (-K) * (p.2 : ℝ)) ∧
        (p.2 : ℝ) ≤ q} := (isClosed_support_maximizerGraph (-K)).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hp := isClosedMap_fst_of_compactSpace _ hc
  apply IsClosed.measurableSet
  convert hp using 1
  ext f
  simp only [mem_ofPred_eq, mem_image, Prod.exists]
  constructor
  · intro h
    refine ⟨f, leftSupport hab f K, ⟨?_, h⟩, rfl⟩
    intro t
    simpa only [neg_mul, ← sub_eq_add_neg] using (support_spec hab f K).1 t
  · rintro ⟨g, t, ⟨ht, hq⟩, rfl⟩
    apply le_trans ((support_spec hab g K).2.2.1 t ?_) hq
    intro u
    simpa only [neg_mul, ← sub_eq_add_neg] using ht u

/-- The latest support point is Borel in the boundary (Corwin–Hammond Definition 5.4). -/
theorem measurable_rightSupport (K : ℝ) :
    Measurable (fun f : C(Icc a b, ℝ) => (rightSupport hab f K : ℝ)) := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply measurable_of_Ici
  intro q
  -- The superlevel is the compact projection of maximizers lying to the right of q.
  have hc : IsClosed {p : C(Icc a b, ℝ) × Icc a b |
      (∀ t, p.1 t + K * (t : ℝ) ≤ p.1 p.2 + K * (p.2 : ℝ)) ∧
        q ≤ (p.2 : ℝ)} := (isClosed_support_maximizerGraph K).inter
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
  have hp := isClosedMap_fst_of_compactSpace _ hc
  apply IsClosed.measurableSet
  convert hp using 1
  ext f
  simp only [mem_ofPred_eq, mem_image, Prod.exists]
  constructor
  · intro h
    exact ⟨f, rightSupport hab f K, ⟨(support_spec hab f K).2.1, h⟩, rfl⟩
  · rintro ⟨g, t, ⟨ht, hq⟩, rfl⟩
    exact hq.trans ((support_spec hab g K).2.2.2 t ht)

end PathLaws.DL
