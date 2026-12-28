/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Chains
public import LeanPool.MandelbrotLocalConnectivity.WyE

/-!
# Waves, E5, part D: the lines `Re = m` under a univalent map of strips

`η` is a map of strips as in `Wy.Et`. The curve `y ↦ η (m + i y)` ends at a real point `m'` for `y
→ 0`; only this limit is used (`Et.sides'` of `WyE.lean`).

* `mono`: two lines do not change places: `m₁ < m₂` gives `m₁' ≤ m₂'`;
* **`btw`**: if `m₁ < m₂ ≤ m₁ + 1` and `m₁' < m₂'`, the part `Z` of the strip between the two
  lines is connected, contains no point `η z` with `Re z ∉ (m₁, m₂)`, and is a neighborhood of
  each real point of `(m₁', m₂')`.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wr5
open MLC.Funnel MLC.Wy MLC.Wy.Et

section
variable {η : ℂ → ℂ} {h h' : ℝ} {d : ℕ} {m m' : ℝ}

/-- two lines do not change places -/
lemma mono (E : Et η h h' d) {m₁ m₂ u v : ℝ} (hm : m₁ < m₂)
    (h1 : Tendsto (fun y : ℝ => η (m₁ + y * I)) (𝓝[>] 0) (𝓝 (u : ℂ)))
    (h2 : Tendsto (fun y : ℝ => η (m₂ + y * I)) (𝓝[>] 0) (𝓝 (v : ℂ))) : u ≤ v :=
  by
  by_contra! hlt
  obtain ⟨A, -, -, a3, -, -, a6⟩ := sides' E h1 hlt (show u < u + 1 by linarith)
  have h3 : Tendsto (fun y : ℝ => η (m₂ + y * I)) (𝓝[>] 0) (𝓝[S h'] (v : ℂ)) :=
    tendsto_nhdsWithin_iff.2
      ⟨h2, by filter_upwards [Ioo_mem_nhdsGT E.h0] with y hy using E.maps (vl_mem hy)⟩
  obtain ⟨y, h4, h5⟩ :=
    ((h3.eventually a3).and
        (show ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 h from Ioo_mem_nhdsGT E.h0)).exists
  exact (a6 _ (vl_mem h5) (by simpa using hm)).2 h4

/-- **The strip between two lines.** -/
theorem btw (E : Et η h h' 1) {m₁ m₂ u v : ℝ} (hm : m₁ < m₂)
    (h1 : Tendsto (fun y : ℝ => η (m₁ + y * I)) (𝓝[>] 0) (𝓝 (u : ℂ)))
    (h2 : Tendsto (fun y : ℝ => η (m₂ + y * I)) (𝓝[>] 0) (𝓝 (v : ℂ))) :
    ∃ Z ⊆ S h',
      IsPreconnected Z ∧
        (∀ z ∈ S h, η z ∈ Z ↔ z.re ∈ Ioo m₁ m₂) ∧
          ∀ s ∈ Ioo u v, ∀ᶠ w in 𝓝[S h'] (s : ℂ), w ∈ Z :=
  by
  have hh := E.h0
  have hlt : h / 2 ∈ Ioo 0 h := ⟨by linarith, by linarith⟩
  have p0 : (((m₁ + m₂) / 2 : ℝ) + (h / 2 : ℝ) * I : ℂ) ∈ S h := vl_mem hlt
  have p1 : (((m₁ + m₂) / 2 : ℝ) + (h / 2 : ℝ) * I : ℂ).re ∈ Ioo m₁ m₂ := by
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero];
    constructor <;> linarith
  set p : ℂ := ((m₁ + m₂) / 2 : ℝ) + (h / 2 : ℝ) * I
  set W := S h' \ (Vl η h m₁ ∪ Vl η h m₂) with hW
  set M := η '' (S h ∩ {z | z.re ∈ Ioo m₁ m₂}) with hM
  have hMc : IsPreconnected M :=
    ((CoverFacts.convex_S h).inter
          ((convex_halfSpace_re_gt m₁).inter
            (convex_halfSpace_re_lt m₂))).isPreconnected.image
      _ (E.hol.continuousOn.mono inter_subset_left)
  have hMW : M ⊆ W := by
    rintro _ ⟨z, ⟨hz, hz1, hz2⟩, rfl⟩
    refine ⟨E.maps hz, fun h3 => ?_⟩
    rcases h3 with h3 | h3
    · exact hz1.ne' ((E.vl_iff hz).1 h3)
    · exact hz2.ne ((E.vl_iff hz).1 h3)
  have hpM : η p ∈ M := ⟨p, ⟨p0, p1⟩, rfl⟩
  set Z := connectedComponentIn W (η p) with hZ
  have hpZ : η p ∈ Z := mem_connectedComponentIn (hMW hpM)
  have hZW : Z ⊆ W := connectedComponentIn_subset _ _
  have hMZ : M ⊆ Z := hMc.subset_connectedComponentIn hpM hMW
  refine
    ⟨Z, hZW.trans sdiff_subset, isPreconnected_connectedComponentIn, fun z hz =>
      ⟨fun h3 => ?_, fun h3 => hMZ ⟨z, ⟨hz, h3⟩, rfl⟩⟩, fun s hs => ?_⟩
  · obtain ⟨A₁, a1, a2, -, -, a5, a6⟩ :=
      sides' E h1 (show u - 1 < u by linarith) (show u < u + 1 by linarith)
    obtain ⟨A₂, b1, b2, -, -, b5, b6⟩ :=
      sides' E h2 (show v - 1 < v by linarith) (show v < v + 1 by linarith)
    have c1 : Z ⊆ (S h' \ Vl η h m₁) \ A₁ :=
      isPreconnected_connectedComponentIn.subset_right_of_subset_union a1 a2
        disjoint_sdiff_right
        (fun w hw => by
          by_cases h4 : w ∈ A₁ <;> [exact .inl h4;
            exact .inr ⟨⟨(hZW hw).1, fun h5 => (hZW hw).2 (.inl h5)⟩, h4⟩])
        ⟨_, hpZ, a6 _ p0 p1.1⟩
    have c2 : Z ⊆ A₂ :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union b1 b2
        disjoint_sdiff_right
        (fun w hw => by
          by_cases h4 : w ∈ A₂ <;> [exact .inl h4;
            exact .inr ⟨⟨(hZW hw).1, fun h5 => (hZW hw).2 (.inr h5)⟩, h4⟩])
        ⟨_, hpZ, b5 _ p0 p1.2⟩
    constructor
    · by_contra! h4
      rcases h4.lt_or_eq with h4 | h4
      · exact (c1 h3).2 (a5 z hz h4)
      · exact (hZW h3).2 (.inl ((E.vl_iff hz).2 h4))
    · by_contra! h4
      rcases h4.lt_or_eq with h4 | h4
      · exact (b6 z hz h4).2 (c2 h3)
      · exact (hZW h3).2 (.inr ((E.vl_iff hz).2 h4.symm))
  · obtain ⟨A₁, a1, a2, -, a4, a5, a6⟩ := sides' E h1 (show u - 1 < u by linarith) hs.1
    obtain ⟨A₂, b1, b2, b3, -, b5, b6⟩ := sides' E h2 hs.2 (show v < v + 1 by linarith)
    filter_upwards [a4, b3] with w hw1 hw2
    set Z' := ((S h' \ Vl η h m₁) \ A₁) ∩ A₂ with hZ'
    have hw' : w ∈ Z' := ⟨hw1, hw2⟩
    have hZo : IsOpen Z' := a2.inter b1
    set C := connectedComponentIn Z' w with hC
    have hCZ : C ⊆ Z' := connectedComponentIn_subset _ _
    have hwC : w ∈ C := mem_connectedComponentIn hw'
    have mem : ∀ z ∈ S h, η z ∈ Z' → z.re ∈ Ioo m₁ m₂ := fun z hz h3 =>
      by
      constructor
      · by_contra! h4
        rcases h4.lt_or_eq with h4 | h4
        · exact h3.1.2 (a5 z hz h4)
        · exact h3.1.1.2 ((E.vl_iff hz).2 h4)
      · by_contra! h4
        rcases h4.lt_or_eq with h4 | h4
        · exact (b6 z hz h4).2 h3.2
        · exfalso
          obtain ⟨z', h5, h6⟩ : ∃ z' ∈ S h, m₂ < z'.re ∧ η z' ∈ A₂ :=
            by
            have h7 : ∀ᶠ x in 𝓝 z, x ∈ S h ∧ η x ∈ A₂ :=
              (show ∀ᶠ x in 𝓝 z, x ∈ S h from (isOpen_S h).mem_nhds hz).and
                ((E.hol.continuousOn.continuousAt ((isOpen_S h).mem_nhds hz)).eventually
                  (b1.mem_nhds h3.2))
            have h8 : Tendsto (fun τ : ℝ => z + τ) (𝓝[>] 0) (𝓝 z) :=
              ((by fun_prop : Continuous fun τ : ℝ => z + τ).tendsto' 0 _
                    (by simp)).mono_left
                nhdsWithin_le_nhds
            obtain ⟨τ, h9, h10⟩ := ((h8.eventually h7).and self_mem_nhdsWithin).exists
            exact ⟨_, h9.1, by have : (0 : ℝ) < τ := h10; simp; linarith, h9.2⟩
          exact (b6 z' h5 h6.1).2 h6.2
    have hZW' : Z' ⊆ W := fun x hx =>
      ⟨hx.1.1.1, fun h3 => by
        rcases h3 with h3 | ⟨y, hy, rfl⟩
        · exact hx.1.1.2 h3
        · have := (mem _ (vl_mem hy) hx).2; simp at this⟩
    obtain ⟨q, q1, q2⟩ : (C ∩ M).Nonempty :=
      by
      by_contra hne
      have hsub : S h' ⊆ C :=
        (CoverFacts.convex_S h').isPreconnected.subset_left_of_subset_union
          hZo.connectedComponentIn isClosed_closure.isOpen_compl
          (disjoint_left.2 fun x hx hx' => hx' (subset_closure hx))
          (fun x hx => by
            by_contra hcon
            obtain ⟨h3, h4⟩ := not_or.1 hcon
            have h4 : x ∈ closure C := not_not.1 h4
            have nZ : x ∉ Z' := fun h5 =>
              h3
                ((isPreconnected_connectedComponentIn.subset_closure (subset_insert x _)
                      (insert_subset h4 subset_closure)).subset_connectedComponentIn
                  (.inr hwC) (insert_subset h5 hCZ) (mem_insert _ _))
            have nA : x ∉ A₁ := fun h5 => by
              obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 h4 _ a1 h5; exact (hCZ y2).1.2 y1
            have nB : x ∉ (S h' \ Vl η h m₂) \ A₂ := fun h5 => by
              obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 h4 _ b2 h5; exact y1.2 (hCZ y2).2
            have line : ∀ m, x ∉ Vl η h m :=
              by
              rintro m ⟨y, hy, rfl⟩
              have ho : IsOpen (η '' S h) :=
                Chains.open_image E.hol E.inj (isOpen_S h) Subset.rfl
              obtain ⟨_, ⟨z, hz, rfl⟩, y2⟩ :=
                mem_closure_iff.1 h4 _ ho (mem_image_of_mem _ (vl_mem hy))
              exact hne ⟨_, y2, z, ⟨hz, mem z hz (hCZ y2)⟩, rfl⟩
            exact nZ ⟨⟨⟨hx, line _⟩, nA⟩, by by_contra h5; exact nB ⟨⟨hx, line _⟩, h5⟩⟩)
          ⟨w, hw1.1.1, hwC⟩
      exact hne ⟨_, hsub (hMW hpM).1, hpM⟩
    have h5 : C ⊆ connectedComponentIn W q :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn q1 (hCZ.trans hZW')
    rw [hZ, connectedComponentIn_eq (hMZ q2)]
    exact h5 hwC
end

end MLC.Wr5
