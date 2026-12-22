/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassMatch
public import LeanPool.LiYau.Form.Dirichlet

/-! # Smooth form lifts of local heat solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}

/-- An F-valued path solving the local generator equation at every time. -/
structure CaloricPath (D : FormData μ F) (I : Set ℝ) (V : Set X) (v : ℝ → X → ℝ) (g : ℝ →
  F) : Prop where
  smooth : ContDiffOn ℝ ∞ g I
  matches_on : ∀ t ∈ I, D.Matches V (g t) (v t)
  equation : ∀ t ∈ I, ∀ φ, D.Test V φ →
    D.mass φ (deriv g t) + D.energy (g t) φ = 0

variable {I J : Set ℝ} {U V : Set X} {v vt w : ℝ → X → ℝ} {g f : ℝ → F}

lemma CaloricPath.diff (h : D.CaloricPath I V v g) (hi : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt g (deriv g t) t :=
  ((h.smooth.differentiableOn (by simp)).differentiableAt (hi.mem_nhds ht)).hasDerivAt

lemma CaloricPath.restrict (h : D.CaloricPath I V v g) (hs : J ⊆ I) :
    D.CaloricPath J V v g :=
  ⟨h.smooth.mono hs,fun t ht => h.matches_on t (hs ht),fun t ht => h.equation t (hs ht)⟩

private lemma differentiate_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ → E} (A B : E →L[ℝ] ℝ) (hi : IsOpen I) (hc : ContDiffOn ℝ ∞ p I)
    (he : ∀ t ∈ I, A (deriv p t) + B (p t) = 0) (t : ℝ) (ht : t ∈ I) :
    A (deriv (deriv p) t) + B (deriv p t) = 0 := by
  have hc' : ContDiffOn ℝ ∞ (deriv p) I := hc.deriv_of_isOpen hi (by simp)
  have a : HasDerivAt (fun r => A (deriv p r)) (A (deriv (deriv p) t)) t :=
    A.hasFDerivAt.comp_hasDerivAt t
      ((hc'.differentiableOn (by simp)).differentiableAt (hi.mem_nhds ht)).hasDerivAt
  have b : HasDerivAt (fun r => B (p r)) (B (deriv p t)) t :=
    B.hasFDerivAt.comp_hasDerivAt t
      ((hc.differentiableOn (by simp)).differentiableAt (hi.mem_nhds ht)).hasDerivAt
  exact (a.fun_add b).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    ((hi.eventually_mem ht).mono fun r hr => he r hr))

lemma CaloricPath.dt [BorelSpace X] (h : D.CaloricPath I V v g) (hi : IsOpen I) (hv : IsOpen V)
    (hd : ∀ t ∈ I, ∀ x ∈ V, HasDerivAt (fun s => v s x) (vt t x) t) :
    D.CaloricPath I V vt (deriv g) := by
  have hc : ContDiffOn ℝ ∞ (deriv g) I := h.smooth.deriv_of_isOpen hi (by simp)
  refine ⟨hc,fun t ht => Matches.derivative hi hv ht h.smooth h.matches_on (hd t ht),?_⟩
  intro t ht φ hφ
  exact differentiate_pair (D.mass φ) (D.energy.flip φ) hi h.smooth
    (fun r hr => h.equation r hr φ hφ) t ht

lemma CaloricPath.add (h : D.CaloricPath I V v g) (h' : D.CaloricPath I V w f)
    (hi : IsOpen I) :
    D.CaloricPath I V (fun t x => v t x + w t x) (fun t => g t + f t) := by
  refine ⟨h.smooth.add h'.smooth,fun t ht => (h.matches_on t ht).add (h'.matches_on t ht),?_⟩
  intro t ht φ hφ
  rw [((h.diff hi ht).fun_add (h'.diff hi ht)).deriv,map_add,map_add]
  change _ + (D.energy (g t) φ + D.energy (f t) φ) = 0
  linarith [h.equation t ht φ hφ,h'.equation t ht φ hφ]

lemma CaloricPath.smul (h : D.CaloricPath I V v g) (hi : IsOpen I) (a : ℝ) :
    D.CaloricPath I V (fun t x => a * v t x) (fun t => a • g t) := by
  refine ⟨(contDiffOn_const (c := a)).smul h.smooth,fun t ht => (h.matches_on t ht).smul a,?_⟩
  intro t ht φ hφ
  change D.mass φ (deriv (a • g) t) + D.energy (a • g t) φ = 0
  rw [((h.diff hi ht).const_smul a).deriv,map_smul,map_smul]
  change a * D.mass φ (deriv g t) + a * D.energy (g t) φ = 0
  rw [← mul_add,h.equation t ht φ hφ,mul_zero]

lemma constant_path [LocallyCompactSpace X] [BorelSpace X] (hd : D.IsDirichlet)
    (k : IsCompact (closure V)) (I : Set ℝ) (ho : IsOpen V) (c : ℝ) :
    ∃ g, D.CaloricPath I V (fun _ _ => c) g := by
  obtain ⟨b,hb⟩ := hd.oneOn k
  let u := c • b
  have hu : D.Matches V u (fun _ => c) := by
    unfold Matches u
    rw [map_smul]
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [hb,Lp.coeFn_smul c (D.j b)] with x he hx hv
    rw [hx,Pi.smul_apply,smul_eq_mul,he (subset_closure hv),mul_one]
  refine ⟨fun _ => u,contDiffOn_const,fun _ _ => hu,?_⟩
  intro t ht φ hφ
  rw [deriv_const,map_zero,zero_add]
  exact hd.stronglyLocal V ho φ hφ u c ((ae_restrict_iff' ho.measurableSet).mp hu)

end
end LiYau.FormData
