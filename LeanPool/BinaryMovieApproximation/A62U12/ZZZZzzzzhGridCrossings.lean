/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzdPlaybackTail
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzgGridDefects

/-! Exact occupancy and displacement of each true S2 crossing at deterministic
grid frames, then under random epoch playback. This is not path-TV stability:
only the crossing ranks are preserved for visits not swallowed by a cell. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open MeasureTheory Set
/-- Index of the first time-grid point at or after the specified shifted boundary. -/
def rankEdge (h a : ℝ) (s : Lengths) (i : ℤ) := ⌈(edge s i-a)/h⌉
theorem rank_bounds {h : ℝ} (hh : 0 < h) (a : ℝ) (s : Lengths) (i : ℤ) :
    edge s i-a≤(rankEdge h a s i:ℝ)*h ∧ (rankEdge h a s i:ℝ)*h<edge s i-a+h := by
  have b := Int.le_ceil ((edge s i-a)/h)
  have c := Int.ceil_lt_add_one ((edge s i-a)/h)
  constructor
  · exact (div_le_iff₀ hh).mp b
  · have v := mul_lt_mul_of_pos_right c hh
    rwa [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at v
theorem grid_owner {h : ℝ} (hh : 0 < h) (a : ℝ) (s : Lengths) (i n : ℤ) :
    rankEdge h a s i≤n ∧ n<rankEdge h a s (i+1) ↔
      edge s i≤a+(n:ℝ)*h ∧ a+(n:ℝ)*h<edge s (i+1) := by
  unfold rankEdge;
  rw [Int.ceil_le,Int.lt_ceil,div_le_iff₀ hh,lt_div_iff₀ hh];
  constructor <;> rintro ⟨l,r⟩ <;> constructor <;> linarith
theorem grid_label {h : ℝ} (hh : 0 < h) (b : Bool) (a : ℝ) (s : Lengths) (hg : good s) (i n : ℤ)
    (hl : rankEdge h a s i ≤ n) (hr : n < rankEdge h a s (i + 1)) :
    paintAt true b (s,a) ((n:ℝ)*h)=on b i :=
  let q := (grid_owner hh a s i n).mp ⟨hl,hr⟩;paint_owns hg b a _ q.1 q.2
theorem grid_switch {h : ℝ} (hh : 0 < h) (b : Bool) (a : ℝ) (s : Lengths) (hg : good s) (i : ℤ)
    (before : h ≤ (s (i - 1) : ℝ)) (after : h ≤ (s i : ℝ)) :
    let n := rankEdge h a s i
    paintAt true b (s,a) (((n-1:ℤ):ℝ)*h)≠paintAt true b (s,a) ((n:ℝ)*h) := by
  let n := rankEdge h a s i
  have incr (j : ℤ) (len : h≤(s j:ℝ)) : rankEdge h a s j<rankEdge h a s (j+1) := by
    have left := (rank_bounds hh a s
      j).2;have right := (rank_bounds hh a s (j+1)).1;rw [edge_next] at right
    exact_mod_cast (lt_of_mul_lt_mul_right
      (by linarith : (rankEdge h a s j:ℝ)*h<(rankEdge h a s (j+1):ℝ)*h) hh.le)
  have past := incr (i-1) before;rw [show i-1+1=i by ring] at past
  have pre : rankEdge h a s (i-1)≤n-1 := by dsimp [n];omega
  have adj : i-1+1=i := by ring
  have e := grid_label hh b a s hg (i-1) (n-1) pre (by rw [adj];dsimp [n];omega)
  change paintAt true b (s,a) (((n-1:ℤ):ℝ)*h)≠_
  rw [e,grid_label hh b a s hg i n le_rfl (incr i after),←adj,on_next];simp
/-- Boolean samples of a movie at consecutive nonnegative mesh times. -/
def frameTape (f : Film) (h : ℝ) : ℕ→Bool := fun j => f ((j:ℝ)*h)
theorem playback_owner {h : ℝ} (hh : 0 < h) (b : Bool) (a : ℝ) (s : Lengths) (hg : good s) (W : ℝ)
    (ω : Epochs) (t : Icc 0 W) (i : ℤ) (lo : rankEdge h a s i ≤ (ticks W t ω : ℤ)) (hi :
      (ticks W t ω : ℤ) < rankEdge h a s (i + 1)) :
    fullPlay W (frameTape (paintAt true b (s,a)) h,ω) t=on b i := by
  simpa only [fullPlay,frameTape,Int.cast_natCast] using grid_label hh b a s hg i (ticks W t
    ω) lo hi
theorem playback_rank_sandwich {W h δ : ℝ} (hh : 0 < h) (ω : Epochs) (t : Icc 0 W) (a : ℝ)
    (s : Lengths) (i : ℤ) (dev : |(ticks W t ω : ℝ) * h - t| ≤ δ) :
    ((t : ℝ) < edge s i - a - δ → (ticks W t ω : ℤ) < rankEdge h a s i) ∧
      (edge s i - a + h + δ ≤ (t : ℝ) → rankEdge h a s i ≤ (ticks W t ω : ℤ)) := by
  obtain ⟨l, r⟩ := abs_le.mp dev
  constructor
  · intro z; unfold rankEdge; rw [Int.lt_ceil, lt_div_iff₀ hh, Int.cast_natCast]; linarith
  · intro z; unfold rankEdge; rw [Int.ceil_le, div_le_iff₀ hh, Int.cast_natCast]; linarith
end A62U12.Ideal
