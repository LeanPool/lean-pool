/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Twin.Pattern
public import LeanPool.SharpSingularity.Janson.Residual

/-!
# First moment of the twin count, with simplicity

For a valid twin pattern `D`, the event "the pairing contains `twinReq D` and is simple" has
probability `pairRatio (nd) (2d) · q(D)`, where `q(D)` is the probability that a uniform pairing
of the residual stubs (those not covered by `D`) is simple. Janson's formula, applied uniformly
over all patterns, gives `q(D) → exp (-(d² - 1)/4)` uniformly.
-/

@[expose] public section


namespace SharpSingularity

open Finset Filter Topology

variable {n d : ℕ}

namespace TwinData

variable {D : TwinData n d} (h : D.Valid)
include h

theorem Valid.H1 : ∀ x y, s(x, y) ∈ twinReq D → stubVertex x ≠ stubVertex y := by
  intro x y hxy
  rcases mem_twinReq.mp hxy with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [pairU, Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun e => h.ψ_ne_u i e.symm
    · exact h.ψ_ne_u i
  · rw [pairV, Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun e => h.ψ_ne_v i e.symm
    · exact h.ψ_ne_v i

theorem Valid.H2 : ∀ x y x' y', s(x, y) ∈ twinReq D → s(x', y') ∈ twinReq D →
    stubVertex x = stubVertex x' → stubVertex y = stubVertex y' → s(x, y) = s(x', y') := by
  intro x y x' y' h1 h2 e1 e2
  refine h.map_injOn h1 h2 ?_
  rw [Sym2.map_mk, Sym2.map_mk, e1, e2]

theorem Valid.H3 : ∀ x y, s(x, y) ∈ twinReq D →
    (∀ z, stubVertex z = stubVertex x → z ∈ matchSupport (twinReq D)) ∨
      (∀ z, stubVertex z = stubVertex y → z ∈ matchSupport (twinReq D)) := by
  intro x y hxy
  have hu : ∀ z, stubVertex z = D.u → z ∈ matchSupport (twinReq D) :=
    fun z hz => h.mem_matchSupport.mpr (Or.inl hz)
  have hv : ∀ z, stubVertex z = D.v → z ∈ matchSupport (twinReq D) :=
    fun z hz => h.mem_matchSupport.mpr (Or.inr (Or.inl hz))
  rcases mem_twinReq.mp hxy with ⟨i, hi⟩ | ⟨i, hi⟩
  · rw [pairU, Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hu
    · exact Or.inr hu
  · rw [pairV, Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hv
    · exact Or.inr hv

theorem Valid.card_matchSupport : (matchSupport (twinReq D)).card = 4 * d := by
  rw [SharpSingularity.card_matchSupport h.isMatching, h.card_twinReq]
  ring

/-- Vertices touched by the pattern lie in `{u, v} ∪ range ψ`. -/
theorem Valid.stubVertex_mem_of_mem {x : Stub n d} (hx : x ∈ matchSupport (twinReq D)) :
    stubVertex x ∈ insert D.u (insert D.v (univ.image D.ψ)) := by
  rcases h.mem_matchSupport.mp hx with hx | hx | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [hx]; exact mem_insert_self _ _
  · rw [hx]; exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))

end TwinData

/-! ### The residual stub system -/

/-- Residual stubs: those not covered by the pattern. -/
abbrev ResStub (D : TwinData n d) := {x : Stub n d // x ∉ matchSupport (twinReq D)}

/-- Vertex map of the residual system. -/
def resVertex (D : TwinData n d) (x : ResStub D) : Fin n := stubVertex x.val

theorem card_resStub {D : TwinData n d} (h : D.Valid) :
    Fintype.card (ResStub D) = n * d - 4 * d := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, h.card_matchSupport, card_stub]

theorem card_fiber_resVertex_le (D : TwinData n d) (w : Fin n) :
    (univ.filter fun x : ResStub D => resVertex D x = w).card ≤ d := by
  refine le_trans ?_ (card_fiber_stubVertex (n := n) (d := d) w).le
  refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) (fun x _ y _ e => Subtype.ext e)
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
  exact hx

theorem card_fiber_resVertex_eq {D : TwinData n d} (h : D.Valid) {w : Fin n}
    (hw : w ∉ insert D.u (insert D.v (univ.image D.ψ))) :
    (univ.filter fun x : ResStub D => resVertex D x = w).card = d := by
  refine le_antisymm (card_fiber_resVertex_le D w) ?_
  refine le_trans (card_fiber_stubVertex (n := n) (d := d) w).ge ?_
  refine card_le_card_of_surjOn Subtype.val ?_
  intro x hx
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
  have hx' : x ∉ matchSupport (twinReq D) := fun hm =>
    hw (hx ▸ h.stubVertex_mem_of_mem hm)
  refine ⟨⟨x, hx'⟩, ?_, rfl⟩
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  exact hx

/-- Bounds on the residual loop count: `(n - d - 2) d² ≤ 2L' + N' ≤ d N'`. -/
theorem resLoops_bounds {D : TwinData n d} (h : D.Valid) :
    (n - (d + 2)) * d ^ 2 ≤ 2 * numLoops (resVertex D) + (n * d - 4 * d) ∧
      2 * numLoops (resVertex D) + (n * d - 4 * d) ≤ d * (n * d - 4 * d) := by
  have key := two_mul_numLoops_add (resVertex D)
  rw [card_resStub h] at key
  rw [key]
  set T := insert D.u (insert D.v (univ.image D.ψ))
  have hT : T.card ≤ d + 2 := by
    refine (card_insert_le _ _).trans ?_
    refine (Nat.add_le_add_right (card_insert_le _ _) 1).trans ?_
    have := card_image_le (s := (univ : Finset (Fin d))) (f := D.ψ)
    rw [card_univ, Fintype.card_fin] at this
    omega
  constructor
  · calc (n - (d + 2)) * d ^ 2 ≤ (univ \ T).card * d ^ 2 := by
          refine Nat.mul_le_mul_right _ ?_
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
          omega
      _ = ∑ w ∈ univ \ T, (univ.filter fun x : ResStub D => resVertex D x = w).card ^ 2 := by
          rw [sum_congr rfl fun w hw => by
            rw [card_fiber_resVertex_eq h (mem_sdiff.mp hw).2], sum_const, smul_eq_mul]
      _ ≤ ∑ w, (univ.filter fun x : ResStub D => resVertex D x = w).card ^ 2 :=
          sum_le_sum_of_subset (subset_univ _)
  · calc ∑ w, (univ.filter fun x : ResStub D => resVertex D x = w).card ^ 2
        ≤ ∑ w, d * (univ.filter fun x : ResStub D => resVertex D x = w).card := by
          refine sum_le_sum fun w _ => ?_
          rw [sq]
          exact Nat.mul_le_mul_right _ (card_fiber_resVertex_le D w)
      _ = d * (n * d - 4 * d) := by
          rw [← mul_sum, ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ,
            card_resStub h]

/-! ### Residual simplicity probability -/

open Classical in
/-- The probability that a uniform pairing of the residual stubs is simple. -/
noncomputable def resSimpleProb (D : TwinData n d) : ℝ :=
  (((allPairings (ResStub D)).filter fun σ' => badCount (resVertex D) σ' = 0).card : ℝ) /
    (allPairings (ResStub D)).card

open Classical in
/-- **Factorisation.** `P(twinReq D ⊆ σ, σ simple) = pairRatio (nd) (2d) · q(D)`. -/
theorem prob_contains_simple_eq {D : TwinData n d} (h : D.Valid) (hn : Even (n * d)) :
    (((allPairings (Stub n d)).filter fun τ =>
        ContainsPairs τ (twinReq D) ∧ badCount stubVertex τ = 0).card : ℝ) /
      pairCount (n * d) = pairRatio (n * d) (2 * d) * resSimpleProb D := by
  have hres := card_residual (f := stubVertex) h.isMatching h.H1 h.H2 h.H3
  have hcard : (allPairings (ResStub D)).card = pairCount (n * d - 2 * (2 * d)) := by
    rw [card_allPairings, card_resStub h]
    congr 1
    omega
  have hev : Even (n * d - 2 * (2 * d)) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k - 2 * d, by omega⟩
  have hpos : (0 : ℝ) < pairCount (n * d - 2 * (2 * d)) := by exact_mod_cast pairCount_pos hev
  unfold resSimpleProb pairRatio
  rw [hcard]
  have : (((allPairings (Stub n d)).filter fun τ =>
      ContainsPairs τ (twinReq D) ∧ badCount stubVertex τ = 0).card : ℝ) =
      (((allPairings (ResStub D)).filter fun σ' => badCount (resVertex D) σ' = 0).card : ℝ) := by
    exact_mod_cast hres
  rw [this]
  field_simp

/-- Index set for uniform statements over twin patterns. -/
abbrev PatIdx (d : ℕ) := Σ m : {n // Even (n * d)}, {D : TwinData m.val d // D.Valid}

/-- The filter `n → ∞` on pattern indices. -/
def patFilter (d : ℕ) : Filter (PatIdx d) := comap (fun j => j.1.val) atTop

/-- **Uniform residual Janson.** `q(D) → exp (-(d² - 1)/4)` uniformly over twin patterns. -/
theorem tendsto_resSimpleProb (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun j : PatIdx d => resSimpleProb j.2.val) (patFilter d)
      (𝓝 (Real.exp (-(((d : ℝ) ^ 2 - 1) / 4)))) := by
  classical
  have hn : Tendsto (fun j : PatIdx d => j.1.val) (patFilter d) atTop := tendsto_comap
  have hlim : Tendsto (fun j : PatIdx d => Fintype.card (ResStub j.2.val)) (patFilter d) atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_sub_atTop_nat (4 * d)).comp hn)
    filter_upwards with j
    rw [card_resStub j.2.property]
    simp only [Function.comp]
    have : j.1.val ≤ j.1.val * d := Nat.le_mul_of_pos_right _ hd
    omega
  have hNr : Tendsto (fun j : PatIdx d => (Fintype.card (ResStub j.2.val) : ℝ)) (patFilter d)
      atTop := tendsto_natCast_atTop_atTop.comp hlim
  have hL : Tendsto (fun j : PatIdx d => (numLoops (resVertex j.2.val) : ℝ) /
      Fintype.card (ResStub j.2.val)) (patFilter d) (𝓝 (((d : ℝ) - 1) / 2)) := by
    have hlow : Tendsto (fun j : PatIdx d => ((d : ℝ) - 1) / 2 -
        (d : ℝ) ^ 3 / (2 * Fintype.card (ResStub j.2.val))) (patFilter d)
        (𝓝 (((d : ℝ) - 1) / 2)) := by
      have : Tendsto (fun j : PatIdx d => (d : ℝ) ^ 3 / (2 * Fintype.card (ResStub j.2.val)))
          (patFilter d) (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hNr.const_mul_atTop (by norm_num))
      simpa using tendsto_const_nhds.sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hn.eventually (eventually_ge_atTop (d + 6))] with j hj
      have hb := (resLoops_bounds j.2.property).1
      rw [card_resStub j.2.property]
      set m := j.1.val
      have hm4 : 4 * d ≤ m * d := Nat.mul_le_mul_right _ (by omega)
      have hcast : ((m * d - 4 * d : ℕ) : ℝ) = (m : ℝ) * d - 4 * d := by
        rw [Nat.cast_sub hm4]; push_cast; ring
      have hcast2 : ((m - (d + 2) : ℕ) : ℝ) = (m : ℝ) - d - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hb' : ((m : ℝ) - d - 2) * d ^ 2 ≤ 2 * numLoops (resVertex j.2.val) +
          ((m : ℝ) * d - 4 * d) := by
        rw [← hcast, ← hcast2]; exact_mod_cast hb
      rw [hcast]
      have hpos : (0 : ℝ) < (m : ℝ) * d - 4 * d := by
        have : ((4 * d : ℕ) : ℝ) < ((m * d : ℕ) : ℝ) := by
          exact_mod_cast (show 4 * d < m * d from
            Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
        push_cast at this; linarith
      have e : ((d : ℝ) - 1) / 2 - (d : ℝ) ^ 3 / (2 * ((m : ℝ) * d - 4 * d)) =
          (((d : ℝ) - 1) * ((m : ℝ) * d - 4 * d) - (d : ℝ) ^ 3) / (2 * ((m : ℝ) * d - 4 * d)) := by
        have hN : (2 * ((m : ℝ) * d - 4 * d)) ≠ 0 := ne_of_gt (by linarith)
        rw [eq_div_iff hN, sub_mul, div_mul_cancel₀ _ hN]
        ring
      rw [e, div_le_div_iff₀ (by linarith) hpos]
      nlinarith
    · filter_upwards [hn.eventually (eventually_ge_atTop (d + 6))] with j hj
      have hb := (resLoops_bounds j.2.property).2
      rw [card_resStub j.2.property]
      set m := j.1.val
      have hpos : 0 < m * d - 4 * d := by
        have : 4 * d < m * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hb' : (2 * numLoops (resVertex j.2.val) : ℝ) + ((m * d - 4 * d : ℕ) : ℝ) ≤
          d * ((m * d - 4 * d : ℕ) : ℝ) := by exact_mod_cast hb
      have hp : (0 : ℝ) < ((m * d - 4 * d : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [div_le_div_iff₀ hp (by norm_num)]
      nlinarith
  have key := tendsto_prob_badCount_eq_zero (ι := PatIdx d) (l := patFilter d)
    (α := fun j => ResStub j.2.val) (V := fun j => Fin j.1.val) (fun j => resVertex j.2.val) d
    (fun j w => card_fiber_resVertex_le j.2.val w)
    (fun j => by
      rw [card_resStub j.2.property]
      obtain ⟨k, hk⟩ := j.1.property
      exact ⟨k - 2 * d, by omega⟩) hlim _ hL
  have hexp : -((((d : ℝ) - 1) / 2) + (((d : ℝ) - 1) / 2) ^ 2) = -(((d : ℝ) ^ 2 - 1) / 4) := by
    ring
  rw [hexp] at key
  refine key.congr fun j => ?_
  rfl

end SharpSingularity
