/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZVFlatRenewal

/-! A fixed list of observed boundary times and successor registers, with a
right-censored final visit. Compare microscopic killed/transfer matrix
products against the register semi-Markov density; at an ordinary origin
the first factor is a tail integral, derived from the stationary row. -/

@[expose] public section
noncomputable section



namespace A62U12.Path
open A62U12.Flow A62U12.Palm A62U12.Physical NormedSpace Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator
variable {W M L : Type*} [Fintype W] [DecidableEq W] [Fintype M] [DecidableEq M] [Fintype L]
  [DecidableEq L] {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Evaluate a site observable against the entry weights of one register state. -/
def enter (u : W) (v : Site A → ℝ) := ∑ l,∑ i,A.entry u l i*v ⟨(u,l),i⟩
/-- Evaluate a site observable against the stationary site weights at a register state. -/
def atOrigin (u : W) (v : Site A → ℝ) := ∑ l,∑ i,A.π u l i*v ⟨(u,l),i⟩
/-- Exit hazard of the branch containing the specified site. -/
def hazardVec (x : Site A) := (A.D (A.mark x.1.1) x.1.2).exit x.2
/-- Evolve an observable for the given duration with the no-crossing block generator. -/
def silent (s : ℝ) (v : Site A → ℝ) := testM (exp (s • Sblock A)) v
/-- Crossing matrix retaining only transitions whose destination register is `u`. -/
def gate (u : W) : Mat (Site A) := fun x y => if y.1.1=u then Eblock A x y else 0
omit [DecidableEq L] [∀ m : M, (l : L) → DecidableEq (X m l)] in
theorem gate_test (u : W) (v : Site A → ℝ) (x : Site A) :
    testM (gate A u) v x = hazardVec A x * A.reg x.1.1 u * enter A u v := by
  simp only [testM, gate, sum_site A, ite_mul, zero_mul, Eblock, Matrix.of_apply, cross,
    enter, hazardVec, Finset.mul_sum, mul_assoc]
  classical
  rw [Finset.sum_eq_single u]
  · simp
  · intro z _ h; simp [h]
  · simp
theorem silent_on (s : ℝ) (v : Site A → ℝ) (u : W) (l : L) (i : X (A.mark u) l) :
    silent A s v ⟨(u,l),i⟩ = testM (exp (s • doobQ (A.D
      (A.mark u) l))) (fun j => v ⟨(u,l),j⟩) i := by
  rw [silent,silent_semigroup,block_test]
/-- Visit duration density from entry into register state `u` through the exit hazard. -/
def density (u : W) (s : ℝ) := enter A u (silent A s (hazardVec A))
/-- Probability mass of no crossing before `s` following entrance at `u`. -/
def survive (u : W) (s : ℝ) := enter A u (silent A s (fun _ => 1))
theorem origin_tail (v : Site A → ℝ) (hv : ∀ x, 0 ≤ v x) (u : W) (s : ℝ) (hs : 0 ≤ s) :
    atOrigin A u (silent A s v)=A.ν u*(∫ t in Ioi s,enter A u (silent A t v)) := by
  let D l := A.D (A.mark u) l
  let b (l:L) := fun i : X (A.mark u) l => v ⟨(u,l),i⟩
  have tail l := residual_green (D l) (b l) (fun i => hv _) s hs
  have entry (t : ℝ) : enter A u (silent A t v)=(∑ l,flux (D l) (D l).start
    (b l) t)/A.p (A.mark u) := by
    simp only [enter,Machine.entry,flux,silent_on,Finset.sum_div,div_mul_eq_mul_div,D,b]
  simp_rw [entry];rw [integral_div,integral_finsetSum _ (fun l _ => (tail l).1)]
  simp_rw [fun l => (tail l).2]
  simp only [atOrigin,Machine.π,silent_on,flux,D,b,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro l _;apply Finset.sum_congr rfl;intro i _;ring
/-- Each pair is (elapsed time to boundary, successor register), not
(duration of successor, successor). The separate r is right censoring. -/
def micro (r : ℝ) : List (ℝ×W) → Site A → ℝ
  | [] => silent A r (fun _ => 1)
  | (s,u)::ls => silent A s (testM (gate A u) (micro r ls))
/-- Weight of successive marked register visits followed by a final survival interval. -/
def visits (r : ℝ) : List (ℝ×W)→W→ℝ
  | [],u => survive A u r
  | (s,w)::ls,u => density A u s*A.reg u w*visits r ls w
theorem step_gate (s : ℝ) (u : W) (v : Site A → ℝ) (x : Site A) :
    silent A s (testM (gate A u) v) x=silent A s (hazardVec A) x*(A.reg x.1.1 u*enter A u v) := by
  rcases x with ⟨⟨w,l⟩,i⟩
  simp only [silent_on]
  simp_rw [fun y => gate_test A u v y]
  simp only [testM,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j _;ring
theorem entrance_stratum (r : ℝ) (ls : List (ℝ × W)) (u : W) :
    enter A u (micro A r ls)=visits A r ls u := by
  induction ls generalizing u with
  | nil => rfl
  | cons a ls ih =>
    rcases a with ⟨s,w⟩
    rw [micro,visits]
    rw [funext (step_gate A s w (micro A r ls)),ih]
    simp only [density,enter,Finset.sum_mul]
    apply Finset.sum_congr rfl;intro l _;apply Finset.sum_congr rfl;intro i _;ring
theorem stationary_stratum (u : W) (r s : ℝ) (hs : 0 ≤ s) (w : W) (ls : List (ℝ × W)) :
    atOrigin A u (micro A r ((s,w)::ls))=
      A.ν u*(∫ t in Ioi s,density A u t)*A.reg u w*visits A r ls w := by
  have hv (x : Site A) : 0≤hazardVec A x := div_nonneg ((A.D _ _).exitNonneg _) ((A.D _ _).pos _).le
  rw [←show atOrigin A u (silent A s
    (hazardVec A))=A.ν u*(∫ t in Ioi s,density A u t) from origin_tail A _ hv u s hs]
  simp only [atOrigin,micro,step_gate,entrance_stratum,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro l _;apply Finset.sum_congr rfl;intro i _;ring
theorem stationary_no_boundary (u : W) (s : ℝ) (hs : 0 ≤ s) :
    atOrigin A u (micro A s [])=A.ν u*(∫ t in Ioi s,survive A u t) :=
  origin_tail A _ (fun _ => zero_le_one) u s hs
end A62U12.Path
