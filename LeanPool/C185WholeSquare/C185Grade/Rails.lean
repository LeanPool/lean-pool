/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Grade.Path
public import LeanPool.C185WholeSquare.C185Mix.Periodic

/-!
# Rails in grade
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter C185Square C185Multi C185Screen C185Mix C185Fine
open scoped Topology
namespace C185Grade
/-- Total variation error after rebuilding the seams of material `ν` using material `μ`. -/
def reverseLoss (N q : ℕ) (hq : 21 ≤ q) (μ ν : Measure ℝ) (s : ℝ) :=
  let L := seams (columns N q hq)
  C185Poisson.tv (fullMass N ν s) (runK (masked (L.map atEdge) ν s) (rebuild μ s L))

/-- With common physical moments through grade three, one common physical reverse
works for the alternative with a constant independent of the seam period. -/
theorem alternative_rails {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t) (M : RunsMatch ν μ
      b c) :
    ∃ A : ℝ, 0≤A ∧ ∀ N q (hq : 21≤q) (s : ℝ), 0<s → s≤1 → s≤r → s≤t →
      reverseLoss N q hq μ ν s ≤ (N:ℝ)^2 / q * (err b s + A*s^4) := by
  obtain ⟨C,hC,bound⟩ := fixed_window_tv K H M
  refine ⟨2*C,by positivity,?_⟩
  intro N q hq s hs h1 hr ht
  have tv := (le_abs_self _).trans (bound s hs h1 ht hr)
  have count : (((N-40)/q * N : ℕ):ℝ) ≤ (N:ℝ)^2 / q := by
    apply (le_div_iff₀ (by exact_mod_cast (by omega : 0<q))).mpr
    have e : (N-40)/q*N*q≤N^2 := by
      rw [Nat.mul_right_comm,pow_two]
      exact Nat.mul_le_mul_right N ((Nat.div_mul_le_self ..).trans (Nat.sub_le ..))
    exact_mod_cast e
  apply (periodic_reverse N q hq H K hs.le h1 ht).trans
  refine mul_le_mul count (by dsimp only at tv; linarith) ?_ (by positivity)
  have bpos := K.slope
  have pos : 0≤ C185Poisson.tv (window ν s) (window μ s) :=
    div_nonneg (tsum_nonneg fun _ => abs_nonneg _) (by norm_num)
  unfold err; positivity

theorem alternative_rail_limit {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [NullSingletonClass μ] [NullSingletonClass ν] {c b r t : ℝ}
    (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν b t) (M : RunsMatch ν μ b c)
    {s : ℕ → ℝ} {B : ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ N in atTop, 0 < s N)
    (hB : Tendsto (fun N : ℕ => (N:ℝ)*(s N)^2) atTop (𝓝 B)) :
    ∃ A : ℝ, 0≤A ∧ ∀ q (hq : 21≤q) ε, 0<ε →
      ∀ᶠ N in atTop, reverseLoss N q hq μ ν (s N) < A*B^2/q + ε := by
  obtain ⟨A,hA,h⟩ := alternative_rails H K M
  refine ⟨A,hA,?_⟩; intro q hq ε hε
  let k := 4*(Fintype.card (Fin 5 ↪ Fin 20) : ℝ)*b^5
  have lim : Tendsto (fun N : ℕ => (N:ℝ)^2/q*(err b (s N)+A*(s N)^4))
      atTop (𝓝 (A*B^2/q)) := by
    have l := ((hB.pow 2).mul ((hs.const_mul k).add_const A)).div_const (q:ℝ)
    simp only [mul_zero,zero_add] at l
    rw [mul_comm A]
    apply l.congr' (Eventually.of_forall fun N => ?_); dsimp [k,err]; ring
  filter_upwards [lim.eventually_lt_const (lt_add_of_pos_right _ hε),hp,
    hs.eventually_lt_const zero_lt_one,
    hs.eventually_lt_const H.radius,hs.eventually_lt_const K.radius] with N g gt g1 gr gt'
  exact (h _ _ hq _ gt g1.le gr.le gt'.le).trans_lt g
end C185Grade
