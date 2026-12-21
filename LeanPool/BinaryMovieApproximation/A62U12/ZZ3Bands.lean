/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZ2RingCurrent
public import Mathlib.Data.Int.Interval

/-! An observable with the biased ring generator inherits the cyclic Green cap
twice. Band cardinalities use the distinct signed lattice readings, not an
assumed probability or independent ending phases. -/

@[expose] public section
noncomputable section
namespace A62U12.Work
open A62U12.Palm
variable {Z : Type*} [Fintype Z] {N : ℕ} [NeZero N]
/-- Clock on one ring coordinate, with projected initial mass and biased nearest-neighbor
transitions. -/
def coordClock (F : Clock Z) (p : Z → ZMod N) (n : ℝ) (hn : 0 ≤ n) : Clock (ZMod N) where
  a i := ∑ z, if p z=i then F.a z else 0
  K i j := (if j=i+1 then 2/3 else 0) + (if j=i-1 then 1/3 else 0)
  rate := 3*n
  nonneg := by intros; positivity
  rateNonneg := by positivity
  stochastic := by intro i; rw [Finset.sum_add_distrib]; simp; norm_num
  startNonneg := by
    intro i
    apply Finset.sum_nonneg
    intro z _
    split <;> first | exact F.startNonneg z | exact le_rfl
  unitStart := by rw [Finset.sum_comm]; simpa using F.unitStart

theorem coord_init (F : Clock Z) (p : Z → ZMod N) (n : ℝ) (hn : 0 ≤ n) (v : ZMod N → ℝ) :
    (∑ z, F.a z*v (p z)) = ∑ i, (coordClock F p n hn).a i*v i := by
  simp only [coordClock,Finset.sum_mul]; rw [Finset.sum_comm]; simp [ite_mul]

theorem coord_res (F : Clock Z) (p : Z → ZMod N) (n : ℝ) (hn : 0 ≤ n) (v : ZMod N → ℝ) (i :
    ZMod N) :
    (coordClock F p n hn).res v i = ringRes n v i := by
  simp [Clock.res,coordClock,act,ringRes,add_mul,Finset.sum_add_distrib,ite_mul]; ring

theorem observed_band (F : Clock Z) (p : Z → ZMod N) {n : ℝ} (hn : 0 < n)
    (gen : ∀ v z, F.res (v ∘ p) z = ringRes n v (p z)) (B : Finset (ZMod N)) :
    (∑ z, (renew F).g z * (if p z ∈ B then 1 else 0)) ≤ B.card*(1/(N:ℝ)+1/n) := by
  let C := coordClock F p n hn.le
  have eq (v : ZMod N → ℝ) (z : Z) : F.res (v ∘ p) z = C.res v (p z) :=
    (gen v z).trans (coord_res F p n hn.le v (p z)).symm
  have first := projected_green F C p (coord_init F p n hn.le) eq
  have second := projected_green (renew F) (renew C) p first eq (fun i => if i ∈ B then 1 else 0)
  rw [second]
  simpa [mul_ite,Finset.sum_filter] using second_ring_band C hn (coord_res F p n hn.le) B

theorem lattice_interval {T : Type*} (s : Finset T) (e : T ↪ ℤ) (lo hi : ℝ)
    (valid : ∀ x ∈ s, lo ≤ (e x : ℝ) ∧ (e x : ℝ) ≤ hi) (width : lo ≤ hi) :
    (s.card:ℝ) ≤ hi-lo+1 := by
  have sub : s.map e ⊆ Finset.Icc ⌈lo⌉ ⌊hi⌋ := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr (valid x hx).1,Int.le_floor.mpr (valid x hx).2⟩
  have inte : ⌈lo⌉ ≤ ⌊hi⌋ + 1 := Int.ceil_le.mpr (by
    push_cast; linarith [Int.lt_floor_add_one hi])
  have card := Finset.card_le_card sub
  rw [Finset.card_map] at card
  have cast : (s.card:ℤ) ≤ (Finset.Icc ⌈lo⌉ ⌊hi⌋).card := by exact_mod_cast card
  rw [Int.card_Icc_of_le _ _ inte] at cast
  have h : (s.card:ℝ) ≤ (⌊hi⌋:ℝ) + 1 - (⌈lo⌉:ℝ) := by exact_mod_cast cast
  linarith [Int.floor_le hi,Int.le_ceil lo]

theorem union_lattice {T : Type*} [DecidableEq T] {S : Type*}
    (D : Finset S) (s : S → Finset T) (e : T ↪ ℤ) (c : S → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (inside : ∀ d ∈ D, ∀ x ∈ s d, c d - a ≤ (e x : ℝ) ∧ (e x : ℝ) ≤ c d + a) :
    ((D.biUnion s).card:ℝ) ≤ D.card*(2*a+1) := by
  have h : ((D.biUnion s).card:ℝ) ≤ ∑ d ∈ D, ((s d).card:ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  apply h.trans
  calc
    _ ≤ ∑ _ ∈ D, (2*a+1) := Finset.sum_le_sum fun d hd =>
      (lattice_interval (s d) e _ _ (inside d hd) (by linarith)).trans (by linarith)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
end A62U12.Work
