/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B316.WordKernel
public import LeanPool.BinaryMovieApproximation.U12B105.NativeProxy

/-! The original pi-refresh and the true rate-1/h uniformization of its
finite sampled-word CTMC, on the actual positive support. -/

@[expose] public section
namespace U12B316
open A62U12 (poissonW)
open Set Function Filter MeasureTheory A62U12.Ideal A62U12.Path A62U12.Flow U12B206 U12B303 U12B105
noncomputable section



open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
private theorem phase_eval_zero (k c hc b) :
    ∀ᵐ p ∂ordinary k c hc b,(filmOf b p).val 0=b := by
  have one : ∀ v : Lengths,edge v 1=(v 0:ℝ) := fun v=>by
    simpa only [edge_zero,zero_add] using edge_next v 0
  have o : ∀ᵐ p ∂ordinary k c hc b,p∈inside :=
    ae_restrict_mem inside_meas
  filter_upwards [physical_good k c hc b,o] with p hp origin
  obtain ⟨v,a⟩:=p
  change 0<a ∧ a<(v 0:ℝ) at origin
  rw [filmOf_true hp]
  have t : paintAt true b (v,a) 0=A62U12.Ideal.on b 0 := by
    apply paint_owns hp b a 0
    · simpa only [edge_zero,add_zero] using origin.1.le
    · simpa only [zero_add,one,add_zero] using origin.2
  simpa only [phase_zero] using t

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- The actual ordinary suspension gives both head symbols positive
mass, with the correct original equal occupancy. -/
theorem ideal_zero_half (k c hc) (b : Bool) :
    idealPath k c hc {f | f.val 0=b}=(2:ℝ≥0∞)⁻¹ := by
  let E : Set U12B206.Film := {f | f.val 0=b}
  have mE : MeasurableSet E :=
    measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_subtype_coe) measurable_const
  have q (d : Bool) : ((ordinary k c hc d).map (filmOf d)) E=if d=b then 1 else 0 := by
    rw [Measure.map_apply (filmOf_meas d) mE]
    have e : (filmOf d) ⁻¹' E=ᵐ[ordinary k c hc d] {p : OriginSpace | d=b} := by
      filter_upwards [phase_eval_zero k c hc d] with p hp
      change ((filmOf d p).val 0=b) ↔ (d=b)
      rw [hp]
    rw [measure_congr e]
    by_cases h : d=b <;> simp [h]
  change idealPath k c hc E=_
  unfold idealPath
  rw [_root_.add_apply,_root_.smul_apply,_root_.smul_apply,q false,q true]
  cases b <;> simp

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
private theorem grid_head_pos (k c hc h b) :
    0<(idealGrid k c hc h).real {w | w 0=b} := by
  have m : MeasurableSet {w : GridWord | w 0=b} :=
    measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  unfold idealGrid Measure.real
  rw [Measure.map_apply (sample_measurable h) m]
  have e : (sample h) ⁻¹' {w | w 0=b}={f : U12B206.Film | f.val 0=b} := by
    ext f
    change (f.val (((0:ℤ):ℝ)*h)=b) ↔ f.val 0=b
    simp
  rw [e,ideal_zero_half,ENNReal.toReal_inv]
  norm_num

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
theorem ideal_words_nontrivial (k c hc h) {m : ℕ} (hm : 0 < m) :
    Nontrivial (PositiveWord (idealGrid k c hc h) m) := by
  obtain ⟨u,u0⟩:=word_head_used (idealGrid k c hc h) hm false (grid_head_pos k c hc h false)
  obtain ⟨v,v0⟩:=word_head_used (idealGrid k c hc h) hm true (grid_head_pos k c hc h true)
  refine ⟨⟨u,v,?_⟩⟩
  intro eq
  rw [eq,v0] at u0
  exact Bool.noConfusion u0

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- A pi-refresh draw takes its word from the same actual stationary
positive-mass word distribution, independently of the prior word. -/
def refreshedWord (P : Measure GridWord) (m : ℕ) (δ : ℝ) (x y : PositiveWord P m) : ℝ :=
  A62U12.refresh (appendKernel P m) (wordPi P m) δ x y

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
theorem refreshed_word_row (P : Measure GridWord) [IsProbabilityMeasure P] (st : stationaryGrid P)
    (m : ℕ) (δ : ℝ) (x : PositiveWord P m) :
    (∑ y,refreshedWord P m δ x y)=1 :=
  A62U12.refresh_stochastic _ _ _ (append_kernel_row P st m) (word_pi_total P m) x

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
theorem refreshed_word_stationary (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    (m : ℕ) (δ : ℝ) (y : PositiveWord P m) :
    (∑ x,wordPi P m x*refreshedWord P m δ x y)=wordPi P m y :=
  A62U12.refresh_invariant _ _ _ (append_kernel_stationary P st m) (word_pi_total P m) y

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
theorem refreshed_word_positive (P : Measure GridWord) (m : ℕ) {δ : ℝ}
    (pos : 0 < δ) (cap : δ ≤ 1) (x y : PositiveWord P m) :
    0<refreshedWord P m δ x y :=
  A62U12.refresh_positive _ _ pos cap (append_kernel_nonneg P m) (word_pi_pos P m) x y

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- Off-diagonal refreshed-word transition probability divided by the time step, with zero
diagonal. -/
def uniformWordRate (P : Measure GridWord) (m : ℕ) (h δ : ℝ) (x y : PositiveWord P m) : ℝ :=
  if x=y then 0 else refreshedWord P m δ x y/h

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
private theorem uniform_word_rate_sub (P : Measure GridWord) (m : ℕ) (h δ : ℝ) (x y :
    PositiveWord P m) :
    uniformWordRate P m h δ x y=(refreshedWord P m δ x y-(if x=y then refreshedWord P m δ x x else
      0))/h := by
  by_cases e : x=y
  · subst y; simp [uniformWordRate]
  · simp [uniformWordRate,e]

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
private theorem uniform_word_exits (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    (m : ℕ) (h δ : ℝ) (x : PositiveWord P m) :
    (∑ y,uniformWordRate P m h δ x y)=(1-refreshedWord P m δ x x)/h := by
  simp_rw [uniform_word_rate_sub]
  rw [←Finset.sum_div,Finset.sum_sub_distrib,refreshed_word_row P st]
  congr 1
  simp

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
private theorem uniform_word_incoming (P : Measure GridWord) [IsProbabilityMeasure P] (st :
    stationaryGrid P)
    (m : ℕ) (h δ : ℝ) (y : PositiveWord P m) :
    (∑ x,wordPi P m x*uniformWordRate P m h δ x y)=
      (wordPi P m y-wordPi P m y*refreshedWord P m δ y y)/h := by
  simp_rw [uniform_word_rate_sub,←mul_div_assoc]
  rw [←Finset.sum_div]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,refreshed_word_stationary P st]
  congr 1
  simp [mul_ite]

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- Finite-state rival with stationary word marginal and refreshed transitions at the given time
scale. -/
def refreshedRival (P : Measure GridWord) [IsProbabilityMeasure P] (st : stationaryGrid P)
    (m : ℕ) [Nontrivial (PositiveWord P m)] {h δ : ℝ} (h0 : 0 < h)
    (d0 : 0 < δ) (d1 : δ ≤ 1) : Rival (PositiveWord P m) where
  π := wordPi P m
  rate := uniformWordRate P m h δ
  positive := word_pi_pos P m
  norm := word_pi_total P m
  nonneg := by
    intro x y
    unfold uniformWordRate
    split_ifs
    · positivity
    · exact div_nonneg (refreshed_word_positive P m d0 d1 x y).le h0.le
  loop := fun x=>by simp [uniformWordRate]
  live := by
    intro x
    obtain ⟨y,ne⟩:=exists_ne x
    have hp : 0<uniformWordRate P m h δ x y := by
      simp only [uniformWordRate,ne.symm,ite_false]
      exact div_pos (refreshed_word_positive P m d0 d1 x y) h0
    refine hp.trans_le (Finset.single_le_sum (fun z _=>?_) (Finset.mem_univ y))
    unfold uniformWordRate
    split_ifs
    · positivity
    · exact div_nonneg (refreshed_word_positive P m d0 d1 x z).le h0.le
  reciprocal := by
    intro x y pos
    have ne : x≠y := by
      rintro rfl
      simp [uniformWordRate] at pos
    simp only [uniformWordRate,ne.symm,ite_false]
    exact div_pos (refreshed_word_positive P m d0 d1 y x) h0
  stationary := by
    intro x
    rw [←Finset.mul_sum,uniform_word_exits P st,uniform_word_incoming P st]
    ring

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- The literal original h²-refresh, h⁻¹-rate finite CTMC, with no
dummy states added and no cap on asymptotic activity. -/
def idealWordRival (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    Rival (PositiveWord (idealGrid k c hc h) m) :=
  letI := ideal_words_nontrivial k c hc h hm
  refreshedRival (idealGrid k c hc h) (ideal_grid_stationary k c hc h) m
     h0 (show 0<h^2 by positivity) (pow_le_one₀ h0.le h1)

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
theorem ideal_word_generator (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    generatorQ (idealWordRival k c hc hm h0 h1) =
      h⁻¹ • ((Matrix.of (refreshedWord (idealGrid k c hc h) m (h^2)) : Mat (PositiveWord
        (idealGrid k c hc h) m))-1) := by
  ext x y
  rw [generator_entry]
  have ex : exits (idealWordRival k c hc hm h0 h1) x =
      (1-refreshedWord (idealGrid k c hc h) m (h^2) x x)/h :=
    uniform_word_exits _ (ideal_grid_stationary k c hc h) _ _ _ _
  change uniformWordRate (idealGrid k c hc h) m h (h^2) x y -
      (if x=y then exits (idealWordRival k c hc hm h0 h1) x else 0)=_
  rw [ex]
  by_cases e : x=y
  · subst y
    simp [uniformWordRate,div_eq_mul_inv]
    ring
  · simp [uniformWordRate,e,div_eq_mul_inv,mul_comm]

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- At every physical time the actual finite generator has the
literal rate-1/h Poisson sum with the original refreshed word step. -/
theorem ideal_word_uniformized (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (t : ℝ)
    (x y : PositiveWord (idealGrid k c hc h) m) :
    let M : Mat (PositiveWord (idealGrid k c hc h) m) :=
        Matrix.of (refreshedWord (idealGrid k c hc h) m (h^2))
    HasSum (fun n=>poissonW (t/h) n*(M^n) x y)
      (propM (generatorQ (idealWordRival k c hc hm h0 h1)) t x y) := by
  dsimp only
  rw [propM,ideal_word_generator,smul_smul,←div_eq_mul_inv]
  exact shifted_matrix_poisson _ _ _ _

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- Actual native stationary regular finite CTMC law, on the original
positive-mass support and with the verified uniformized generator. -/
theorem ideal_word_native_law (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c)
    {m : ℕ} (hm : 0 < m) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) :
    ∃ P : Measure (RegularPath (PositiveWord (idealGrid k c hc h) m)),IsProbabilityMeasure P ∧
      hiddenLaw (rivalSkeleton (idealWordRival k c hc hm h0 h1)) (P.map Subtype.val) ∧
      ∀ t,P.map (timeShift t)=P := by
  obtain ⟨seed,_⟩:=word_head_used (idealGrid k c hc h) hm false (grid_head_pos k c hc h false)
  obtain ⟨P,p,law,s,_⟩:=rival_cadlag_law (idealWordRival k c hc hm h0 h1) seed
  exact ⟨P,p,law,s⟩

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- Exact dyadic realization of the original length ceiling h⁻². -/
def approximationLength (j : ℕ) : ℕ := 2^((j+1)*2)

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- Dyadic sampling step at approximation level `j`, using the next finer mesh index. -/
def approximationStep (j : ℕ) : ℝ := U12B176.mesh (j+1)

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
theorem approximation_length_pos (j : ℕ) : 0<approximationLength j := by
  unfold approximationLength
  positivity

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
theorem approximation_clock_exact (j : ℕ) :
    (approximationLength j:ℝ)=(1/approximationStep j)^2 := by
  simp [approximationLength,approximationStep,U12B176.mesh,Nat.cast_pow,pow_mul]

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
theorem approximation_step_pos (j : ℕ) : 0<approximationStep j := U12B176.mesh_pos _

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
theorem approximation_step_le_one (j : ℕ) : approximationStep j≤1 := by
  unfold approximationStep U12B176.mesh
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- The original positive-word state set at the actual dyadic scale. -/
abbrev ApproxWord (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (j : ℕ) :=
  PositiveWord (idealGrid k c hc (approximationStep j)) (approximationLength j)

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- Finite word-state rival at the chosen approximation level for the ideal film. -/
def approximatingRival (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (j : ℕ) :
    Rival (ApproxWord k c hc j) :=
  idealWordRival k c hc (approximation_length_pos j) (approximation_step_pos
    j) (approximation_step_le_one j)

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- Visible Boolean label of an approximating state, read from its first word coordinate. -/
def approxLabel (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (j : ℕ)
    (w : ApproxWord k c hc j) : Bool :=
  w.val ⟨0,approximation_length_pos j⟩

open scoped Classical ENNReal NNReal Topology Matrix.Norms.Operator in
/-- Existence of the authentic finite regular family, with literal
state sets and generator at all dyadic scales. Convergence of its
observed laws is a separate theorem, not asserted here. -/
theorem actual_dyadic_word_family (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) :
    ∃ P : ∀ j,Measure (RegularPath (ApproxWord k c hc j)),
      ∀ j,IsProbabilityMeasure (P j) ∧
        hiddenLaw (rivalSkeleton (approximatingRival k c hc j)) ((P j).map Subtype.val) ∧
        ∀ t,(P j).map (timeShift t)=P j := by
  have each (j : ℕ) := ideal_word_native_law k c hc (approximation_length_pos j)
    (approximation_step_pos j) (approximation_step_le_one j)
  choose P p using each
  exact ⟨P,p⟩

end
end U12B316
