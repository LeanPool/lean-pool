/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzyIdealStationarity
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzfCadlagStationary

/-! The S2 suspension actually consists of locally finite, right-continuous
alternating binary visits. Its global stationary/reversible film measure
is the evaluation law of these paths, not just unrelated window models. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Path MeasureTheory Set
open scoped ENNReal NNReal
theorem edge_strict {v : Lengths} (h : good v) : StrictMono (edge v) := by
  apply strictMono_int_of_lt_succ;
  intro n;
  rw [edge_next];
  exact lt_add_of_pos_right _ (by exact_mod_cast h.1 n)
theorem owning_visit {v : Lengths} (h : good v) (s : ℝ) : ∃! n : ℤ,edge v n≤s ∧ s<edge v (n+1) := by
  have m := edge_strict h
  obtain ⟨u,hu⟩ := h.2.1 s;obtain ⟨l,hl⟩ := h.2.2 s
  obtain ⟨n,hn,hmax⟩ := Int.exists_greatest_of_bdd (P:=fun j => edge v j≤s)
    ⟨u,fun z hz => (m.lt_iff_lt.mp (hz.trans_lt hu)).le⟩ ⟨l,hl.le⟩
  have hi : s<edge v (n+1) := by by_contra! q;have := hmax _ q;omega
  refine ⟨n,⟨hn,hi⟩,?_⟩
  intro j hj;apply le_antisymm (hmax j hj.1)
  have := m.lt_iff_lt.mp (hn.trans_lt hj.2);omega
theorem paint_owns {v : Lengths} (h : good v) (b : Bool) (a t : ℝ) {n : ℤ}
    (lo : edge v n ≤ a + t) (hi : a + t < edge v (n + 1)) : paintAt true b (v,a) t=on b n := by
  classical
  cases e : on b n
  · apply decide_eq_false; rintro ⟨j,hj,l,r⟩
    have eq : j=n := (owning_visit h (a+t)).unique ⟨l,r⟩ ⟨lo,hi⟩;rw [eq,e] at hj;contradiction
  · exact decide_eq_true ⟨n,e,lo,hi⟩
theorem film_regular {v : Lengths} (h : good v) (b : Bool) (a : ℝ) :
    stepRegular (paintAt true b (v,a)) := by
  intro t;obtain ⟨n,⟨lo,hi⟩,_⟩ := owning_visit h (a+t)
  refine ⟨⟨edge v (n+1)-a,by linarith,?_⟩,?_⟩
  · intro s ts sb
    exact (paint_owns h b a s (n:=n)
      (by linarith) (by linarith)).trans (paint_owns h b a t lo hi).symm
  · rcases lt_or_eq_of_le lo with lt|eq
    · exact ⟨edge v n-a,by linarith,on b n,
        fun s h1 h2 => paint_owns h b a s (by linarith) (by linarith)⟩
    · have gap := edge_strict h (show n-1<n by omega)
      refine ⟨edge v (n-1)-a,by linarith,on b (n-1),
          fun s h1 h2 => paint_owns h b a s (by linarith) ?_⟩
      rw [show n-1+1=n by omega];linarith
theorem ae_regular_paint (k c hc b) :
    ∀ᵐ p ∂ordinary k c hc b,stepRegular (paintAt true b p) := (physical_good k c hc b).mono (fun p
      hp => film_regular hp b p.2)
theorem ideal_properties (k c hc) :
    IsProbabilityMeasure (idealFilm k c hc) ∧ (∀ d,(idealFilm k c hc).map
      (slide d)=idealFilm k c hc) ∧
    (idealFilm k c hc).map backwards=idealFilm k c hc ∧
    (∀ b,∀ᵐ p ∂ordinary k c hc b,stepRegular (paintAt true b p)) ∧
    (∀ I : Finset Ix,I.card≤2*(k+1) → ∀ E : Ix→Set ℝ≥0,(∀ i,MeasurableSet (E i)) →
      indexed k c hc ((I:Set Ix).pi E)=∏ i ∈ I,expLaw (E i)) :=
  ⟨inferInstance,ideal_stationary k c hc,physical_reversal k c hc,ae_regular_paint k c hc,
    fun I hi => low_order_rectangle k c hc I (order_bound k I hi)⟩
end A62U12.Ideal
