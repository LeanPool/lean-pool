/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Mix.Blocks

/-!
# Periodic in mix
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter C185Multi C185Collar C185Screen C185End C185Square C185Fine
open scoped Topology
namespace C185Mix
/-- Embed the periodic seam positions with spacing q and initial column twenty. -/
def rail (N q : ℕ) (hq : 21 ≤ q) : Fin ((N-40)/q) ↪ Column N :=
  ⟨fun i => by
    have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt i.isLt)
    have g := Nat.div_mul_le_self (N-40) q
    rw [Nat.succ_mul] at h
    exact ⟨⟨i.val*q+20,by omega⟩,by dsimp only; omega,by dsimp only; omega⟩,
    by intro i j h; apply Fin.ext
       have eq := congrArg (fun c : Column N => c.val.val) h
       change i.val*q+20=j.val*q+20 at eq
       exact Nat.eq_of_mul_eq_mul_right (by omega : 0<q) (Nat.add_right_cancel eq)⟩
/-- The finite set of periodic seam columns in the interior of the square. -/
def columns (N q : ℕ) (hq : 21 ≤ q) := Finset.univ.map (rail N q hq)
theorem rails_spaced (N q : ℕ) (hq : 21 ≤ q) : spaced (columns N q hq) := by
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx; obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hy
  have nij : i≠j := fun eq => ne (congrArg _ eq)
  change i.val*q+20+20 < j.val*q+20 ∨ j.val*q+20+20 < i.val*q+20
  rcases lt_trichotomy i.val j.val with l|e|g
  · have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt l); rw [Nat.succ_mul] at h; omega
  · exact False.elim (nij (Fin.ext e))
  · have h := Nat.mul_le_mul_right q (Nat.succ_le_of_lt g); rw [Nat.succ_mul] at h; omega
theorem periodic_count (N q : ℕ) (hq : 21 ≤ q) : (seams (columns N q hq)).length=((N-40)/q)*N := by
  rw [seam_count]; simp [columns]
private theorem budget_le {N : ℕ} (L : List (Patch N)) (d s D : ℝ) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    budget d s D L ≤ L.length * (err d s + 2*D) := by
  induction L with
  | nil => simp [budget]
  | cons a L ih =>
    have ha : cost d s a ≤ err d s := by
      have pos : 0 ≤ (Fintype.card (Fin 5 ↪ Fin 20) : ℝ)*(d*s)^5 := by positivity
      cases a with
      | mid _ => exact le_rfl
      | left _ _ _ => dsimp [cost,errOne,err]; linarith
      | right _ _ _ => dsimp [cost,errOne,err]; linarith
    change cost d s a + 2*D + budget d s D L ≤ _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]; linarith
theorem periodic_reverse (N q : ℕ) (hq : 21 ≤ q)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    let L := seams (columns N q hq)
    C185Poisson.tv (fullMass N ν s) (runK (masked (L.map atEdge) ν s) (rebuild μ s L)) ≤
      (((N-40)/q)*N : ℕ) * (err d s + 2*C185Poisson.tv (window ν s) (window μ s)) := by
  intro L
  apply (mixed_reverse L (all_seams_legal _ (rails_spaced N q hq)) H K hs h1 ht).trans
  simpa only [L,periodic_count] using budget_le L d s _ K.slope.le hs
/-- No assumption of matching or fourth-order accuracy is needed under the reference. -/
theorem reference_limit (q : ℕ) (hq : 21 ≤ q) {μ : Measure ℝ} [IsProbabilityMeasure μ]
  [NullSingletonClass μ]
    {c r : ℝ} (H : C185Physical.LinearTail μ c r) {s : ℕ → ℝ} {B : ℝ}
    (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 ≤ s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    Tendsto (fun N => let L := seams (columns N q hq)
      C185Poisson.tv (fullMass N μ (s N)) (runK (masked (L.map atEdge) μ (s N)) (rebuild μ (s
        N) L)))
      atTop (𝓝 0) := by
  have top : Tendsto (fun N : ℕ => (N:ℝ)^2 * err c (s N)) atTop (𝓝 0) := by
    have t := ((hB.pow 2).mul hs).mul_const (4 * (Fintype.card (Fin 5 ↪ Fin 20) : ℝ) * c^5)
    simp only [mul_zero,zero_mul] at t
    apply t.congr' (Eventually.of_forall fun N => ?_); dsimp [err]; ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · exact Eventually.of_forall fun N => div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)
  · filter_upwards [hp,hs.eventually_lt_const zero_lt_one,
    hs.eventually_lt_const H.radius] with N h h1 hr
    have z := periodic_reverse N q hq H H h h1.le hr.le
    have zero : C185Poisson.tv (window μ (s N)) (window μ (s N))=0 := by simp [C185Poisson.tv]
    rw [zero,mul_zero,add_zero] at z
    apply z.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · have n : (N-40)/q*N≤N^2 := by
        rw [pow_two]; exact Nat.mul_le_mul_right N ((Nat.div_le_self ..).trans (Nat.sub_le ..))
      exact_mod_cast n
    · have hc := H.slope; unfold err; positivity
end C185Mix
