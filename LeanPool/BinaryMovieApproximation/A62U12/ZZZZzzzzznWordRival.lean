/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzzzzmOriginalPeak

/-! The upper witness and lower quantified class meet on the same hidden
generator and binary observation. The positive stationary row and symmetric
support of the actual S2 word array are derived, not postulated. -/

@[expose] public section
noncomputable section




namespace A62U12.Ideal
open A62U12.Flow A62U12.Path Matrix NormedSpace Filter MeasureTheory Set
open scoped Matrix.Norms.Operator Topology ENNReal NNReal
open A62U12.Family A62U12.Bridge A62U12.Accuracy A62U12.Palm A62U12.Physical A62U12.Mark
section
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
omit [DecidableEq L] [DecidableEq W] in
theorem machine_balance (i : Site A) : (∑ j,rho A i*physical A i j)=∑ j,rho A j*physical A j i := by
  classical
  let w : Site A→ℝ := fun j=> if j=i then 1 else 0
  have h := stationary_gradient A w
  simp only [w,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have mask (x : Site A) : (∑ j,if x=i then physical A x j else 0)=(if x=i then ∑ j,physical A x j
    else 0) := by split <;> simp_all
  simp only [mask,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  rw [←Finset.mul_sum]
  linarith
omit [DecidableEq L] [DecidableEq W] in
theorem machine_positive (norm : (∑ x, rho A x) = 1)
    (reach : ∀ x y, 0 < physical A x y ∨ ∃ z,
        0 < physical A x z ∧ 0 < physical A z y) (y : Site A) :
    0<rho A y := by
  classical
  have nn (i : Site A) : 0≤rho A i:=A.pi_nonneg i.1.1 i.1.2 i.2
  have existe : ∃ x,0<rho A x := by
    by_contra! h
    have z (x : Site A) : rho A x=0 := (h x).antisymm (nn x)
    simp [z] at norm
  have step (i j : Site A) (hi : 0<rho A i) (hij : 0<physical A i j) : 0<rho A j := by
    have sum := (mul_pos hi hij).trans_le
      (Finset.single_le_sum (s:=Finset.univ) (f:=fun x=>rho A x*physical A x j)
        (fun k _ => mul_nonneg (nn k) (rates_pos A k j)) (Finset.mem_univ i))
    rw [←machine_balance] at sum
    rw [←Finset.mul_sum] at sum
    exact pos_of_mul_pos_left sum (Finset.sum_nonneg fun i _ => rates_pos A j i)
  obtain ⟨x,hx⟩:=existe
  rcases reach x y with h|⟨z,h,j⟩
  · exact step x y hx h
  · exact step z y (step x z hx h) j
/-- Build a rival from normalized physical rates with no loops, live exits, reversible support
and short connections. -/
def arrayRival (norm : (∑ x, rho A x) = 1) (loops : ∀ x, physical A x x = 0)
    (lives : ∀ x, 0 < ∑ y, physical A x y)
    (rev : ∀ x y, 0 < physical A x y → 0 < physical A y x)
    (reach : ∀ x y, 0 < physical A x y ∨ ∃ z, 0 < physical A x z ∧ 0 < physical A z y) :
    Rival (Site A) where
  π := rho A
  rate := physical A
  positive := machine_positive A norm reach
  norm := norm
  nonneg := rates_pos A
  loop := loops
  live := lives
  reciprocal := rev
  stationary := machine_balance A
variable (nm : (∑ x, rho A x) = 1) (lp : ∀ x, physical A x x = 0)
  (lv : ∀ x, 0 < ∑ y, physical A x y) (rv : ∀ x y, 0 < physical A x y → 0 < physical A y x)
  (rc : ∀ x y, 0 < physical A x y ∨ ∃ z, 0 < physical A x z ∧ 0 < physical A z y)
local notation "C" => arrayRival A nm lp lv rv rc
theorem array_generator : generatorQ C=full A := by
  ext i j;rw [generator_entry];rfl
omit [DecidableEq L] [DecidableEq W] in
theorem array_affinity : dissipation C=entropy A := by rfl
theorem array_step (p : Option (ℝ × Site A)) (t : ℝ) (x : Site A) :
    (rivalSkeleton C).step p t x=(physicalSkeleton A nm).step p t x := by
  cases p with
  | none => rfl
  | some q =>
    obtain ⟨s,y⟩:=q
    change ENNReal.ofReal (propM (generatorQ C) (t-s) y x)=ENNReal.ofReal (forward A (t-s) y x)
    rw [array_generator];rfl
theorem array_frames (p : Option (ℝ × Site A)) (ls : List ℝ) (F : ℝ → Set (Site A)) :
    frameWeight (rivalSkeleton C) F p ls=frameWeight (physicalSkeleton A nm) F p ls := by
  induction ls generalizing p with
  | nil => rfl
  | cons t ls ih => simp only [frameWeight,array_step,ih]
variable [MeasurableSpace (Site A)] [MeasurableSingletonClass (Site A)]
omit [MeasurableSingletonClass (A62U12.Physical.Site A)] in
theorem array_law {μ : Measure (ℝ → Site A)} (law : hiddenLaw (physicalSkeleton A nm) μ) :
    hiddenLaw (rivalSkeleton C) μ := by
  intro l h F;rw [law l h F,array_frames]
end
section
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
    (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "A" => wordMachine k u J B ha G cal
theorem word_reciprocity (x y : Site A) (h : 0 < physical A x y) : 0<physical A y x := by
  by_cases clr : x.1.1.1=y.1.1.1
  · have reg0 (x y : Site A) (e : x.1.1.1=y.1.1.1) : (A).reg x.1.1 y.1.1=0 := by
      apply le_antisymm _ ((A).reg0 ..)
      exact le_of_not_gt (fun p => (opposite_support (appendPerm (2*k+1)
        (Word k)) J x.1.1 y.1.1).mp p e.symm)
    have base (x y : Site A) (e : x.1.1.1=y.1.1.1) :
        physical A x y=baseInner A x y*pot A y/pot A x := by
      rw [physical_conjugate];simp [Physical.raw,rawCross,reg0 x y e]
    rw [base x y clr] at h
    have x0 := pos_of_mul_pos_left ((div_pos_iff_of_pos_right (pot_pos A x)).mp h) (pot_pos A y).le
    have rr : baseInner A x y≤2*baseInner A y x :=
      base_reciprocal B J (fun i => (u i).D) (fun i => (u i).g) ha G (fun i => (u i).low)
        (fun _ => 1/2) (by intro i;norm_num) (wordRegister k J _ cal) x y
    rw [base y x clr.symm]
    exact div_pos (mul_pos (by linarith) (pot_pos A x)) (pot_pos A y)
  · exact opposite_micro k u J B ha G cal y x (Ne.symm clr)
/-- Instantiate the rival with the word machine’s rates and its common finite hidden state
space. -/
def wordRival (hB : 0 < B) (nm : (∑ x, rho A x) = 1) : Rival (Site A) :=
  arrayRival A nm (no_micro_loop k u J B ha G cal) (fun x
    => by rw [exact_escape k u J B ha G cal hB];positivity)
    (word_reciprocity k u J B ha G cal) (path_at_most_two k u J B ha G cal)
end
end A62U12.Ideal
