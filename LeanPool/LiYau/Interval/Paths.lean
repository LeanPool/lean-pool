/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.SliceEquation
public import LeanPool.LiYau.Form.ClassPath

/-! # Smooth form lifts of local heat solutions -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace LiYau.Interval

/-- An F-valued path solving the local generator equation at every time. -/
abbrev CaloricPath (I : Set ℝ) (V : Set X) (v : ℝ → X → ℝ) (g : ℝ → F) : Prop :=
  FormData.CaloricPath form I V v g

variable {I J : Set ℝ} {U V : Set X} {v vt w : ℝ → X → ℝ} {g f : ℝ → F}

lemma CaloricPath.diff (h : CaloricPath I V v g) (hi : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt g (deriv g t) t :=
  FormData.CaloricPath.diff h hi ht

lemma CaloricPath.restrict (h : CaloricPath I V v g) (hs : J ⊆ I) :
    CaloricPath J V v g :=
  FormData.CaloricPath.restrict h hs

lemma CaloricPath.dt (h : CaloricPath I V v g) (hi : IsOpen I) (hv : IsOpen V)
    (hd : ∀ t ∈ I, ∀ x ∈ V, HasDerivAt (fun s => v s x) (vt t x) t) :
    CaloricPath I V vt (deriv g) :=
  FormData.CaloricPath.dt h hi hv hd

lemma CaloricPath.add (h : CaloricPath I V v g) (h' : CaloricPath I V w f)
    (hi : IsOpen I) :
    CaloricPath I V (fun t x => v t x + w t x) (fun t => g t + f t) :=
  FormData.CaloricPath.add h h' hi

lemma CaloricPath.smul (h : CaloricPath I V v g) (hi : IsOpen I) (a : ℝ) :
    CaloricPath I V (fun t x => a * v t x) (fun t => a • g t) :=
  FormData.CaloricPath.smul h hi a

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
    unfold Matches FormData.Matches
    filter_upwards [ae_restrict_of_ae (he t ht),ae_restrict_mem hv.measurableSet] with x hx hV
    rw [hx,h1 x hV,one_mul]
  refine ⟨g,hg,hm,?_⟩
  intro t ht φ hφ
  rw [form.mass_eq]
  exact slice_equation hi h.1 hv hs hg hm t ht φ hφ

end LiYau.Interval
