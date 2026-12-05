/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.WeightedClockIdentifiability.Headline.C109LocalWitnessLift
public import LeanPool.WeightedClockIdentifiability.Headline.C109SmallSeed

/-! The fixed singleton and pair gap polynomials each have an isolated
positive witness at every length, by their exact short-seed values. -/

@[expose] public section

open Matrix C109CycleReduction C109IsolatedIncidence C109LocalWitnessLift
open C109SubdivisionTransfer C109PhysicalReadout
open CXS6106n.MatrixObservations CXS6106n.ObservationSeparation CXS6106n.SparseDeterminants

namespace C109GapWitnesses

noncomputable section

variable {n : ℕ}

/-- Embed two distinct path labels with the given names. -/
def pairEmbedding (u v : Path n) (hne : u ≠ v) : Fin 2 ↪ Path n :=
  ⟨![u,v], by
    intro j k hj
    fin_cases j <;> fin_cases k
    · rfl
    · exact (hne hj).elim
    · exact (hne hj.symm).elim
    · rfl⟩

theorem two_for_one (u : Path n) : ∃ s : Fin 2 ↪ Path n, s 0 = u := by
  by_cases hu : u = 0
  · subst u
    exact ⟨pairEmbedding 0 1 (by intro h; have hv := congrArg Fin.val h; simp at hv),rfl⟩
  · exact ⟨pairEmbedding u 0 hu,rfl⟩

/-- Any two tested labels lie in the anchors plus two named path positions. -/
theorem scope_for_pair (u v : Control n) :
    ∃ (s : Fin 2 ↪ Path n) (a b : Scope 2), embed s a = u ∧ embed s b = v := by
  rcases u with u | u <;> rcases v with v | v
  · exact ⟨pairEmbedding 0 1 (by intro h; have hv := congrArg Fin.val h; simp at hv),
      .inl u, .inl v, rfl, rfl⟩
  · obtain ⟨s,hs⟩ := two_for_one v
    exact ⟨s,.inl u,.inr 0,rfl,congrArg path hs⟩
  · obtain ⟨s,hs⟩ := two_for_one u
    exact ⟨s,.inr 0,.inl v,congrArg path hs,rfl⟩
  · by_cases h : u = v
    · subst v
      obtain ⟨s,hs⟩ := two_for_one u
      exact ⟨s,.inr 0,.inr 0,congrArg path hs,congrArg path hs⟩
    · exact ⟨pairEmbedding u v h,.inr 0,.inr 1,rfl,rfl⟩

/-- A singleton or a distinct pair in the five-label scope. -/
abbrev Probe := Scope 2 ⊕ {uv : Scope 2 × Scope 2 // uv.1 ≠ uv.2}

/-- Determinant of the singleton or pair perturbation at the given amplitude. -/
def responseDet (p : Probe) (d : ℝ) (X : Matrix (Scope 2) (Scope 2) ℝ) : ℝ :=
  match p with
  | .inl a => 1 + d * X a a
  | .inr ⟨(a,b),_⟩ =>
      1 + d * (X a a + X b b) + d ^ 2 * (X a a * X b b - X a b * X b a)

/-- The cross-multiplied two-amplitude response gap. -/
def gap (p : Probe) (v : Values 2) : ℝ :=
  responseDet p 1 v.2.1 * responseDet p 2 v.1 -
    responseDet p 2 v.2.1 * responseDet p 1 v.1

private theorem responseDet_continuous (p : Probe) (d : ℝ) :
    Continuous (responseDet p d) := by
  have h (i j : Scope 2) : Continuous fun X : Matrix (Scope 2) (Scope 2) ℝ ↦ X i j :=
    continuous_apply_apply i j
  rcases p with a | ⟨⟨a,b⟩,hne⟩
  · exact continuous_const.add (continuous_const.mul (h a a))
  · exact (continuous_const.add (continuous_const.mul ((h a a).add (h b b)))).add
      (continuous_const.mul (((h a a).mul (h b b)).sub ((h a b).mul (h b a))))

theorem gap_continuous (p : Probe) : Continuous (gap p) :=
  (((responseDet_continuous p 1).comp continuous_snd.fst).mul
    ((responseDet_continuous p 2).comp continuous_fst)).sub
  (((responseDet_continuous p 2).comp continuous_snd.fst).mul
    ((responseDet_continuous p 1).comp continuous_fst))

/-- Lift the seed probe to the selected path labels at amplitude `d`. -/
def increments (s : Fin 2 ↪ Path n) (d : ℝ) : Probe → Control n → ℝ
  | .inl a => singletonIncrement (embed s a) d
  | .inr ⟨(a,b),_⟩ => pairIncrement (embed s a) (embed s b) d

private theorem match_det (s : Fin 2 ↪ Path n) (p : Probe) (d : ℝ)
    (X : Matrix (Control n) (Control n) ℝ) :
    responseDet p d (X.submatrix (embed s) (embed s)) =
      (1 + diagonal (increments s d p) * X).det := by
  rcases p with a | ⟨⟨a,b⟩,hne⟩
  · rw [increments,singleton_det]
    rfl
  · rw [increments,pair_det _ _ _ (fun h ↦ hne ((embed s).injective h))]
    rfl

theorem gap_iff (s : Fin 2 ↪ Path n) (x : Model n (n + 3) (Control n)) (p : Probe) :
    gap p (values s x) ≠ 0 ↔
      response (A x) (B x) (increments s 1 p) ≠ response (A x) (B x) (increments s 2 p) := by
  have pos (p : Probe) (d : ℝ) (hd : 0 ≤ d) (i : Control n) :
      0 < 1 + increments s d p i := by
    rcases p with a | ⟨⟨a,b⟩,hne⟩ <;>
      simp only [increments,singletonIncrement,pairIncrement] <;> split_ifs <;> linarith
  have h₁ := denominator x (increments s 1 p) (pos p 1 (by norm_num))
  have h₂ := denominator x (increments s 2 p) (pos p 2 (by norm_num))
  unfold gap values response
  simp only [match_det]
  exact not_congr (sub_eq_zero.trans (div_eq_div_iff h₁ h₂).symm)

/-- Every named singleton and pair gap survives to an actual positive core
at the full requested length, though each can use a different witness. -/
theorem positive_witness (s : Fin 2 ↪ Path n) (p : Probe) :
    Witness s (gap p) := by
  apply every_length (gap p) (gap_continuous p) (by decide)
  intro s₀
  let x := C109EnergyModel.seed 0
  have hx : isolated 0 x.f x.r x.hf x.hr = x := by rfl
  refine ⟨x.f,x.r,x.hf,x.hr,?_,?_⟩
  · change ∀ k : Scope 2, _ ≠ (0 : ℝ)
    rw [hx]
    exact fun k ↦ C109EnergyModel.seed_signal 0 (embed s₀ k)
  · rw [hx,gap_iff]
    rcases p with a | ⟨⟨a,b⟩,hne⟩
    · exact C109SmallSeed.singleton_gap (embed s₀ a)
    · exact C109SmallSeed.pair_gap (embed s₀ a) (embed s₀ b) (fun h ↦ hne ((embed s₀).injective h))

end

end C109GapWitnesses

end
