/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.SliceEquation

/-! # Smooth form lifts of local heat solutions -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

/-- An F-valued path solving the local generator equation at every time. -/
structure CaloricPath (I : Set ℝ) (V : Set X) (v : ℝ → X → ℝ) (g : ℝ → F) : Prop where
  smooth : ContDiffOn ℝ ∞ g I
  matches_on : ∀ t ∈ I, Matches V (g t) (v t)
  equation : ∀ t ∈ I, ∀ φ, form.Test V φ →
    form.mass φ (deriv g t) + form.energy (g t) φ = 0

variable {I J : Set ℝ} {U V : Set X} {v vt w : ℝ → X → ℝ} {g f : ℝ → F}

lemma CaloricPath.diff (h : CaloricPath I V v g) (hi : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt g (deriv g t) t :=
  ((h.smooth.differentiableOn (by simp)).differentiableAt (hi.mem_nhds ht)).hasDerivAt

lemma CaloricPath.restrict (h : CaloricPath I V v g) (hs : J ⊆ I) :
    CaloricPath J V v g :=
  ⟨h.smooth.mono hs,fun t ht => h.matches_on t (hs ht),fun t ht => h.equation t (hs ht)⟩

private lemma differentiate_pair {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

lemma CaloricPath.dt (h : CaloricPath I V v g) (hi : IsOpen I) (hv : IsOpen V)
    (hd : ∀ t ∈ I, ∀ x ∈ V, HasDerivAt (fun s => v s x) (vt t x) t) :
    CaloricPath I V vt (deriv g) := by
  have hc : ContDiffOn ℝ ∞ (deriv g) I := h.smooth.deriv_of_isOpen hi (by simp)
  refine ⟨hc,fun t ht => Matches.derivative hi hv ht h.smooth h.matches_on (hd t ht),?_⟩
  intro t ht φ hφ
  exact differentiate_pair (form.mass φ) (form.energy.flip φ) hi h.smooth
    (fun r hr => h.equation r hr φ hφ) t ht

lemma CaloricPath.add (h : CaloricPath I V v g) (h' : CaloricPath I V w f)
    (hi : IsOpen I) :
    CaloricPath I V (fun t x => v t x + w t x) (fun t => g t + f t) := by
  refine ⟨h.smooth.add h'.smooth,fun t ht => (h.matches_on t ht).add (h'.matches_on t ht),?_⟩
  intro t ht φ hφ
  rw [((h.diff hi ht).fun_add (h'.diff hi ht)).deriv,map_add,map_add]
  change _ + (form.energy (g t) φ + form.energy (f t) φ) = 0
  linarith [h.equation t ht φ hφ,h'.equation t ht φ hφ]

lemma CaloricPath.smul (h : CaloricPath I V v g) (hi : IsOpen I) (a : ℝ) :
    CaloricPath I V (fun t x => a * v t x) (fun t => a • g t) := by
  refine ⟨(contDiffOn_const (c := a)).smul h.smooth,fun t ht => (h.matches_on t ht).smul a,?_⟩
  intro t ht φ hφ
  change form.mass φ (deriv (a • g) t) + form.energy (a • g t) φ = 0
  rw [((h.diff hi ht).const_smul a).deriv,map_smul,map_smul]
  change a * form.mass φ (deriv g t) + a * form.energy (g t) φ = 0
  rw [← mul_add,h.equation t ht φ hφ,mul_zero]

lemma constant_path (I : Set ℝ) (ho : IsOpen V) (c : ℝ) :
    ∃ g, CaloricPath I V (fun _ _ => c) g := by
  obtain ⟨u,hu⟩ := OnPatch.const V c
  refine ⟨fun _ => u,contDiffOn_const,fun _ _ => hu,?_⟩
  intro t ht φ hφ
  rw [deriv_const,map_zero,zero_add]
  exact stronglyLocal V ho φ hφ u c ((ae_restrict_iff' ho.measurableSet).mp hu)

theorem regular_path (hi : IsOpen I) (ho : IsOpen U) (hv : IsOpen V)
    (hs : closure V ⊆ U) (h : form.RegularOn I U v vt) :
    ∃ g, CaloricPath I V v g := by
  obtain ⟨χ,k,hl,hs',h1⟩ := local_cutoff ho hs
  obtain ⟨g,hg,he⟩ := h.2.2 χ k hl (HasCompactSupport.of_compactSpace _) hs'
  have hm : ∀ t ∈ I, Matches V (g t) (v t) := by
    intro t ht
    unfold Matches
    filter_upwards [ae_restrict_of_ae (he t ht),ae_restrict_mem hv.measurableSet] with x hx hV
    rw [hx,h1 x hV,one_mul]
  refine ⟨g,hg,hm,?_⟩
  intro t ht φ hφ
  rw [form.mass_eq]
  exact slice_equation hi h.1 hv hs hg hm t ht φ hφ

end LiYau.Interval
