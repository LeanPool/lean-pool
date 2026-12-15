/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import Mathlib.Tactic.Ring

/-! Dyadic cut locations and transition splits for the portions trimmed from the option core. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- At marked radii, both the half-radius boundaries and the boundaries of a fixed dyadic hole
are exact layer cuts. The dyadic size of the hole is also needed to paste the shell tests. -/
theorem restore_mark_dyadic_offsets (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000)
    (j : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ r ∈ markRadii h₀ k, ∃ s q : ℕ,
      (r : ℝ) = 2 * s * (k ^ 19 : ℕ) ∧
      (2 : ℝ)⁻¹ ^ j * r = (2 : ℝ) ^ q * (k ^ 19 : ℕ) := by
  obtain ⟨k₁, hdiv⟩ := pow_dvd_of_mem_markRadii h₀ hh₀ hh₀' (j + 1)
  refine ⟨max 2 k₁, ?_⟩
  intro k hk r hr
  obtain ⟨m, _, hm, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hmR : (r : ℝ) = (2 : ℝ) ^ m * (k ^ 19 : ℕ) := by exact_mod_cast hm
  have hD := hdiv k ((le_max_right ..).trans hk) r hr 1 (Or.inl rfl) (2 ^ m) (by
    rw [one_mul, hmR]
    push_cast
    rfl)
  have hjm : j + 1 ≤ m := by
    have hh := Nat.le_of_dvd (by positivity : 0 < 2 ^ m) hD
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hh
  refine ⟨2 ^ (m - 1), m - j, ?_, ?_⟩
  · have hm' : m = (m - 1) + 1 := by omega
    rw [hmR]
    conv_lhs => rw [hm', pow_succ]
    push_cast
    ring
  · have hm' : m = (m - j) + j := by omega
    rw [hmR]
    conv_lhs => rw [hm', pow_add]
    rw [inv_pow]
    field_simp

/-- An integral layer offset removes the rounding in the scaled cut. -/
theorem restore_scaledCut_eq_of_mul {L : ℕ} (hL : (0 : ℝ) < L) (o : Site)
    {r u : ℝ} {a : ℤ} (ha : u * r = (a : ℝ) * L) :
    scaledCut L r o u = (o.1 : ℤ) + a := by
  rw [scaledCut, ha, mul_div_cancel_right₀ _ hL.ne', Int.floor_intCast]

/-- The given dyadic hole has the inherited integer cut indices in both sign conventions. -/
theorem restore_hole_floor_cuts {L : ℕ} (hL : (0 : ℝ) < L) (o : Site)
    {r h : ℝ} {s : ℕ} (hs : h * r = (s : ℝ) * L) :
    ⌊h * r / L⌋₊ = s ∧ scaledCut L r o (-h) = (o.1 : ℤ) - s ∧
      scaledCut L r o h = (o.1 : ℤ) + s := by
  refine ⟨?_, ?_, restore_scaledCut_eq_of_mul hL o (by exact_mod_cast hs)⟩
  · rw [hs, mul_div_cancel_right₀ _ hL.ne', Nat.floor_natCast]
  · have hs' : -h * r = (((-(s : ℤ)) : ℤ) : ℝ) * L := by
      push_cast
      rw [neg_mul, neg_mul, hs]
    simpa only [sub_eq_add_neg] using restore_scaledCut_eq_of_mul hL o hs'

/-- The two bands fall in the retained portions after the endpoint and central corrections. -/
theorem restore_band_layer_brackets {L : ℕ} (o : Site) {r h : ℝ} (hr : 0 ≤ r)
    (hh : h < 1 / 16) {x : Edge 1} (hx : InBands L r o x) :
    (scaledCut L r o (-7 / 16) ≤ layerOf L x ∧ layerOf L x < scaledCut L r o (-h)) ∨
    (scaledCut L r o (1 / 8) ≤ layerOf L x ∧ layerOf L x < scaledCut L r o (7 / 16)) := by
  have hm : Monotone (scaledCut L r o) := by
    intro a b hab
    unfold scaledCut
    exact add_le_add_right (Int.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hab hr) (by positivity : 0 ≤ (L : ℝ)))) _
  rcases hx.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨(hm (by norm_num)).trans ha, hb.trans_le (hm (by linarith only [hh]))⟩
  · exact Or.inr ⟨(hm (by norm_num)).trans ha, hb.trans_le (hm (by norm_num))⟩

private theorem restore_split_at_layer {L : ℕ} (hL : 1 ≤ L) {i j c : ℤ}
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) (hπ : IsLayeredWalk L i j π)
    (hu : u.1 ≤ c * L) (hv : c * L ≤ v.1) :
    ∃ (x : Vertex 1) (p : (latticeGraph 1).Walk u x) (q : (latticeGraph 1).Walk x v),
      x.1 = c * L ∧ π = p.append q ∧ IsLayeredWalk L i c p ∧ IsLayeredWalk L c j q := by
  have hL₀ : 0 ≤ (L : ℤ) := Int.natCast_nonneg L
  induction π with
  | nil =>
    exact ⟨_, .nil, .nil, hu.antisymm hv, rfl, by simp [IsLayeredWalk], by simp [IsLayeredWalk]⟩
  | @cons u z v h π ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, z), h⟩
    let l := layerOf L ⟨d.edge, d.edge_mem⟩
    have hd : d ∈ (π.cons h).darts := List.mem_cons_self
    have hstrip := (inLayer_iff_mem_stripEdgeSet hL l ⟨d.edge, d.edge_mem⟩).mp
      ⟨(hπ.1 d hd).1, rfl⟩
    have hpair := hπ.2
    rw [Walk.darts_cons, List.map_cons, List.pairwise_cons] at hpair
    by_cases hcl : c ≤ l
    · have hleft := (hstrip.1 u (Sym2.mem_mk_left u z)).1
      refine ⟨u, .nil, π.cons h, hu.antisymm ?_, rfl, by simp [IsLayeredWalk], ⟨?_, hπ.2⟩⟩
      · exact (mul_le_mul_of_nonneg_right hcl hL₀).trans hleft
      · intro e he
        obtain ⟨hn, _, hj⟩ := hπ.1 e he
        refine ⟨hn, ?_, hj⟩
        rw [Walk.darts_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact hcl
        · exact hcl.trans (hpair.1 _ (List.mem_map_of_mem he))
    · have htail : IsLayeredWalk L i j π :=
        ⟨fun e he => hπ.1 e (List.mem_cons_of_mem _ he), hpair.2⟩
      have hright := (hstrip.1 z (Sym2.mem_mk_right u z)).2
      have hz := hright.trans (mul_le_mul_of_nonneg_right (show l + 1 ≤ c by omega) hL₀)
      obtain ⟨x, p, q, hx, hpq, hp, hq⟩ := ih htail hz hv
      refine ⟨x, p.cons h, q, hx, congrArg (Walk.cons h) hpq, ⟨?_, ?_⟩, hq⟩
      · intro e he
        rw [Walk.darts_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact ⟨(hπ.1 d hd).1, (hπ.1 d hd).2.1, lt_of_not_ge hcl⟩
        · exact hp.1 e he
      · rw [Walk.darts_cons, List.map_cons, List.pairwise_cons]
        refine ⟨fun l' hl' => ?_, hp.2⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl'
        have hmem : e ∈ π.darts := by
          rw [hpq, Walk.darts_append]
          exact List.mem_append_left _ he
        exact hpair.1 _ (List.mem_map_of_mem hmem)

/-- Split a layered walk at an intermediate cut, also when the walk's endpoints lie inside
layers. This is used to trim the option between the first-to-last visiting dart segments. -/
theorem restore_split_at_cut {L : ℕ} (hL : 1 ≤ L) {i j c : ℤ}
    {u v : Vertex 1} (π : (latticeGraph 1).Walk u v) (hπ : IsLayeredWalk L i j π)
    (hu : u.1 ≤ c * L) (hv : c * L ≤ v.1) :
    ∃ (p : (latticeGraph 1).Walk u (cutSite L c (walkCutHeight L c π)))
      (q : (latticeGraph 1).Walk (cutSite L c (walkCutHeight L c π)) v),
      π = p.append q ∧ IsLayeredWalk L i c p ∧ IsLayeredWalk L c j q := by
  obtain ⟨x, p, q, hx, he, hp, hq⟩ := restore_split_at_layer hL π hπ hu hv
  have hh : walkCutHeight L c π = x.2 0 := by
    change (cutPoint L c π).2 0 = _
    conv_lhs => rw [he]
    rw [cutPoint, sep_cutIndex_append _ _ hp hq, Walk.getVert_append', ite_eq_left le_rfl,
      Walk.getVert_length]
  have hsite : cutSite L c (walkCutHeight L c π) = x := by
    apply Prod.ext
    · exact hx.symm
    · funext r
      rw [Subsingleton.elim r (0 : Fin 1)]
      exact hh
  rw [hsite]
  exact ⟨p, q, he, hp, hq⟩

end FPPCurvature
