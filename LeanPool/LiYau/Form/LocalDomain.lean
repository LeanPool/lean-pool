/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Algebra

/-! # The spatial local form domain and its bounded algebra -/

@[expose] public section

open Set Filter Topology MeasureTheory
namespace LiYau.FormData
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}

/-- Local agreement with domain representatives on open neighborhoods. -/
def LocalDomain (D : FormData μ F) (U : Set X) (f : X → ℝ) : Prop :=
  ∀ x ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    ∃ a : F, ∀ᵐ y ∂μ, y ∈ V → D.j a y = f y

variable {U V : Set X} {f g : X → ℝ}

theorem LocalDomain.mono (hf : D.LocalDomain U f) (i : V ⊆ U) : D.LocalDomain V f :=
  fun x hx => hf x (i hx)

theorem LocalDomain.sUnion {S : Set (Set X)} (hf : ∀ U ∈ S, D.LocalDomain U f) :
    D.LocalDomain (⋃₀ S) f := by
  rintro x ⟨U,hU,hx⟩
  exact hf U hU x hx

theorem LocalDomain.of_global {a : F} (e : ⇑(D.j a) =ᵐ[μ] f) : D.LocalDomain U f :=
  fun _ _ => ⟨univ,isOpen_univ,mem_univ _,a,e.mono fun _ hy _ => hy⟩

theorem LocalDomain.congr (hf : D.LocalDomain U f) (he : f =ᵐ[μ] g) : D.LocalDomain U g := by
  intro x hx
  obtain ⟨W,o,m,a,e⟩ := hf x hx
  refine ⟨W,o,m,a,?_⟩
  filter_upwards [e,he] with y hy hye h
  exact (hy h).trans hye

theorem LocalDomain.linear (hf : D.LocalDomain U f) (hg : D.LocalDomain U g) (r s : ℝ) :
    D.LocalDomain U (fun x => r*f x + s*g x) := by
  intro x hx
  obtain ⟨V,o,m,a,e⟩ := hf x hx
  obtain ⟨W,p,n,b,d⟩ := hg x hx
  refine ⟨V ∩ W,o.inter p,⟨m,n⟩,r • a + s • b,?_⟩
  rw [map_add,map_smul,map_smul]
  filter_upwards [e,d,Lp.coeFn_smul r (D.j a),Lp.coeFn_smul s (D.j b),
    Lp.coeFn_add (r • D.j a) (s • D.j b)] with y h1 h2 h3 h4 h5 hy
  rw [h5,Pi.add_apply,h3,h4,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    h1 hy.1,h2 hy.2]

variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)

include h

omit [CompleteSpace F] [SecondCountableTopology X] [BorelSpace X] [μ.Regular] in
theorem IsDirichlet.local_const (U : Set X) (c : ℝ) : D.LocalDomain U (fun _ => c) := by
  intro x _
  obtain ⟨V,o,m,k⟩ := exists_isOpen_superset_and_isCompact_closure (isCompact_singleton (x := x))
  obtain ⟨b,hb⟩ := h.oneOn k
  refine ⟨V,o,m (mem_singleton x),c • b,?_⟩
  rw [map_smul]
  filter_upwards [hb,Lp.coeFn_smul c (D.j b)] with y he hs hy
  rw [hs,Pi.smul_apply,smul_eq_mul,he (subset_closure hy),mul_one]

theorem IsDirichlet.local_clip (hf : D.LocalDomain U f) {M : ℝ} (hm : 0 ≤ M)
    (b : ∀ y, |f y| ≤ M) {x : X} (hx : x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ a : F,
      (∀ᵐ y ∂μ, |D.j a y| ≤ M) ∧ (∀ᵐ y ∂μ, y ∈ V → D.j a y = f y) := by
  obtain ⟨W,o,m,u,e⟩ := hf x hx
  obtain ⟨a,p,_⟩ := h.bounded_clip u hm
  refine ⟨W,o,m,a,p.mono fun _ he => he.1,?_⟩
  filter_upwards [p,e] with y hy he hw
  exact (hy.2 (by rw [he hw]; exact b y)).trans (he hw)

theorem IsDirichlet.local_product (hf : D.LocalDomain U f) (hg : D.LocalDomain U g)
    (bf : ∃ M, ∀ x, |f x| ≤ M) (bg : ∃ N, ∀ x, |g x| ≤ N) :
    D.LocalDomain U (fun x => f x * g x) := by
  obtain ⟨M,bf⟩ := bf
  obtain ⟨N,bg⟩ := bg
  intro x hx
  obtain ⟨V,o,m,a,ba,e⟩ := h.local_clip hf ((abs_nonneg _).trans (bf x)) bf hx
  obtain ⟨W,p,n,b,bb,d⟩ := h.local_clip hg ((abs_nonneg _).trans (bg x)) bg hx
  obtain ⟨c,hc⟩ := h.bounded_product a b ba bb
  refine ⟨V ∩ W,o.inter p,⟨m,n⟩,c,?_⟩
  filter_upwards [e,d,hc] with y he hd hy h'
  rw [hy,he h'.1,hd h'.2]

end
end LiYau.FormData
