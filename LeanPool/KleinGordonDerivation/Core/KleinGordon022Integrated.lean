/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module
public import LeanPool.KleinGordonDerivation.Core.KleinGordon016Data

/-! # Integrated stability on the infinite transverse lattice

All finite subsets are allowed. No summability of the reference wave itself
is needed. Only the difference is required to have a finite total bound.
-/
@[expose] public section
namespace KleinGordonFormal.Integrated
open Filter Topology
noncomputable section

/-- Absolute weighted sum over a finite set of sites. -/
def cost (w : ℝ) (S : Finset Site) (u : Site → ℝ) := ∑ i ∈ S, |w * u i|

/-- Uniform cost bound over all finite regions. -/
def Cap (w : ℝ) (u : Site → ℝ) (M : ℝ) := ∀ S, cost w S u ≤ M

variable {w A B : ℝ} {u v : Site → ℝ}

theorem Cap.nonneg (hu : Cap w u A) : 0 ≤ A := by
  simpa [cost] using hu ∅

theorem Cap.mono (hu : Cap w u A) (le : A ≤ B) : Cap w u B :=
  fun S => (hu S).trans le

theorem triangle (w : ℝ) (S : Finset Site) (u v : Site → ℝ) :
    cost w S (fun i => u i + v i) ≤ cost w S u + cost w S v := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [mul_add]; exact abs_add_le _ _

theorem Cap.add (hu : Cap w u A) (hv : Cap w v B) :
    Cap w (fun i => u i + v i) (A + B) :=
  fun S => (triangle _ _ _ _).trans (add_le_add (hu S) (hv S))

theorem Cap.mul (hu : Cap w u A) (c : ℝ) : Cap w (fun i => c * u i) (|c| * A) := by
  intro S
  have e := mul_le_mul_of_nonneg_left (hu S) (abs_nonneg c)
  simp only [cost,Finset.mul_sum,mul_left_comm w c,abs_mul c] at e ⊢
  exact e

theorem Cap.translate (hu : Cap w u A) (b : Bond) :
    Cap w (fun i => u (shift i b)) A := by
  intro S
  have inj : Function.Injective (fun i => shift i b) := by
    intro i j e
    exact add_right_cancel (show i + b.offset = j + b.offset from e)
  have z := hu (S.image fun i => shift i b)
  rwa [cost,Finset.sum_image inj.injOn] at z

private theorem bonds (hu : Cap w u A) (bs : List Bond) :
    Cap w (fun i => (bs.map fun b => (b.weight : ℝ) * (u (shift i b) - u i)).sum)
      (2 * A * (bs.map fun b => (b.weight : ℝ)).sum) := by
  induction bs with
  | nil => simp [Cap,cost]
  | cons b bs ih =>
    have delta : Cap w (fun i => u (shift i b) - u i) (2*A) := by
      simpa [sub_eq_add_neg,two_mul] using (hu.translate b).add (hu.mul (-1))
    simp only [List.map_cons,List.sum_cons]
    apply ((delta.mul b.weight).add ih).mono
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ b.weight)]
    exact le_of_eq (by ring)

theorem Cap.force (hu : Cap w u A) :
    Cap w (scalarForce chi0 u) (forceLipschitz * A) := by
  have s := bonds hu directedBonds
  change Cap _ _ (2*A*c19WeightSum) at s
  rw [c19_weight_sum] at s
  have z := (hu.mul (-361)).add (s.mul 2)
  rw [force_lipschitz_value]
  unfold scalarForce
  norm_num [square,chi0] at z ⊢
  exact z.mono (by linarith)

/-- Common bound for the position and velocity profiles. -/
def Bound (w : ℝ) (s : ScalarPhase) (E : ℝ) :=
  Cap w s.position E ∧ Cap w s.velocity E

theorem Bound.mono {s : ScalarPhase} (p : Bound w s A) (le : A ≤ B) :
    Bound w s B := ⟨p.1.mono le, p.2.mono le⟩

theorem step {dt : ℝ} (hd : 0 ≤ dt) (hu : dt ≤ 1)
    {s : ScalarPhase} (p : Bound w s A) :
    Bound w (phaseStep dt s) (growthFactor dt * A) := by
  have ha := p.1.nonneg
  have v := p.2.add (p.1.force.mul dt)
  rw [abs_of_nonneg hd] at v
  have z := p.1.add (v.mul dt)
  rw [abs_of_nonneg hd] at z
  have hL := force_lipschitz_nonnegative
  simp only [Bound,phaseStep,phaseStepForced,mul_zero,add_zero]
  constructor
  · exact z.mono (by
      unfold growthFactor
      nlinarith [show 0 ≤ dt*(1-dt)*(forceLipschitz*A) from
        mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hu)) (mul_nonneg hL ha)])
  · exact v.mono (by unfold growthFactor; nlinarith [mul_nonneg hd ha])

/-- Uniform in the chosen measurement region and bounded time interval. -/
theorem stability {p q : ScalarPhase} {dt T : ℝ} (hd : 0 ≤ dt) (hu : dt ≤ 1)
    (start : Bound w (p.sub q) A) (n : ℕ) (time : n * dt ≤ T) :
    Bound w ((nativePhaseEvolution dt p n).sub (nativePhaseEvolution dt q n))
      (Real.exp (458 * T) * A) := by
  have steps (j : ℕ) : Bound w
      ((nativePhaseEvolution dt p j).sub (nativePhaseEvolution dt q j))
      (growthFactor dt ^ j * A) := by
    induction j with
    | zero => simpa [nativePhaseEvolution] using start
    | succ j ih =>
      rw [nativePhaseEvolution,nativePhaseEvolution,
        show ∀ a b, (phaseStep dt a).sub (phaseStep dt b) = phaseStep dt (a.sub b)
          from phase_step_difference dt (fun _ => 0), pow_succ',mul_assoc]
      exact step hd hu ih
  have t := growth_power_exp_bound dt T n hd time
  rw [force_lipschitz_value] at t
  norm_num at t
  exact (steps n).mono (mul_le_mul_of_nonneg_right t start.1.nonneg)

/-- A spatial approximation in integrated error can be perturbed by an
arbitrary tail controlled only in the same integrated norm. -/
theorem transfer {p q ref : ScalarPhase} {dt T : ℝ} (hd : 0 ≤ dt) (hu : dt ≤ 1)
    (start : Bound w (p.sub q) A) (n : ℕ) (time : n * dt ≤ T)
    (approx : Bound w (ref.sub (nativePhaseEvolution dt p n)) B) :
    Bound w (ref.sub (nativePhaseEvolution dt q n)) (B + Real.exp (458 * T) * A) := by
  have z := stability hd hu start n time
  constructor
  · simpa [ScalarPhase.sub] using approx.1.add z.1
  · simpa [ScalarPhase.sub] using approx.2.add z.2

theorem spike_bound {h : ℝ} (hh : 0 ≤ h) :
    Bound (h ^ 3) (spike.sub ⟨fun _ => 0, fun _ => 0⟩) (h ^ 3) := by
  constructor
  · intro S
    have eq (i : Site) : |h^3 * (spike.position i - 0)| =
        if i = (0,0,0) then h^3 else 0 := by
      by_cases e : i = (0,0,0) <;> simp [spike,e,abs_of_nonneg hh]
    simp only [cost,ScalarPhase.sub,eq]
    rw [Finset.sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  · intro S
    simpa [cost, ScalarPhase.sub, spike] using (show 0 ≤ h^3 by positivity)

/-- The stage 16 spike fails uniform reconstruction. Its integrated
difference from the zero solution vanishes even on growing site sets. -/
theorem spike_limit {h dt : ℕ → ℝ} {T : ℝ} (n : ℕ → ℕ) (S : ℕ → Finset Site)
    (refineGrid : Tendsto h atTop (𝓝 0)) (hh : ∀ j, 0 ≤ h j)
    (hd : ∀ j, 0 ≤ dt j) (hu : ∀ j, dt j ≤ 1) (time : ∀ j, n j * dt j ≤ T) :
    let diff := fun j => (nativePhaseEvolution (dt j) spike (n j)).sub
      (nativePhaseEvolution (dt j) ⟨fun _ => 0,fun _ => 0⟩ (n j))
    Tendsto (fun j => cost (h j ^ 3) (S j) (diff j).position) atTop (𝓝 0) ∧
    Tendsto (fun j => cost (h j ^ 3) (S j) (diff j).velocity) atTop (𝓝 0) := by
  have lim : Tendsto (fun j => Real.exp (458*T) * h j ^ 3) atTop (𝓝 0) := by
    simpa using (refineGrid.pow 3).const_mul (Real.exp (458*T))
  have e (j : ℕ) := stability (hd j) (hu j) (spike_bound (hh j)) (n j) (time j)
  exact ⟨squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun j => (e j).1 (S j)) lim,
    squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun j => (e j).2 (S j)) lim⟩

/-- Joint position and velocity bound in a specified region. -/
def Region (w : ℝ) (S : Finset Site) (s : ScalarPhase) (E : ℝ) :=
  cost w S s.position ≤ E ∧ cost w S s.velocity ≤ E

private theorem regional {S : Finset Site} (hw : 0 ≤ w) (budget : S.card * w ≤ B)
    {z : Site → ℝ} (approx : UniformBound (fun i => z i - u i) A)
    {E : ℝ} (err : Cap w (fun i => u i - v i) E) :
    cost w S (fun i => z i - v i) ≤ B * A + E := by
  have nz := uniformBound_nonnegative approx
  have t : cost w S (fun i => z i - u i) ≤ B*A := by
    calc
      _ ≤ ∑ _i ∈ S, w*A := Finset.sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (approx i) hw
      _ = (S.card*w)*A := by rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ B*A := mul_le_mul_of_nonneg_right budget nz
  simpa using (triangle w S (fun i => z i - u i) (fun i => u i - v i)).trans
    (add_le_add t (err S))

/-- The reference only needs a uniform approximation on the grid, as in
stage 14. The extra initial tail needs an integrated bound only. -/
theorem regional_transfer {p q ref : ScalarPhase} {dt T V : ℝ}
    (hd : 0 ≤ dt) (hu : dt ≤ 1) (start : Bound w (p.sub q) A)
    (n : ℕ) (time : n * dt ≤ T)
    (approx : PhaseErrorBound ref (nativePhaseEvolution dt p n) B)
    (hw : 0 ≤ w) (S : Finset Site) (volume : S.card * w ≤ V) :
    Region w S (ref.sub (nativePhaseEvolution dt q n)) (V * B + Real.exp (458 * T) * A) := by
  have z := stability hd hu start n time
  exact ⟨regional hw volume approx.1 z.1, regional hw volume approx.2 z.2⟩

/-- Vanishing integrated tails transfer convergence on observation
regions of bounded volume, even when the tail fails to vanish at a site. -/
theorem regional_limit {p q ref : ℕ → ScalarPhase} {dt h a b : ℕ → ℝ}
    {T V : ℝ} (n : ℕ → ℕ) (S : ℕ → Finset Site)
    (hd : ∀ j, 0 ≤ dt j) (hu : ∀ j, dt j ≤ 1) (time : ∀ j, n j * dt j ≤ T)
    (hh : ∀ j, 0 ≤ h j) (volume : ∀ j, (S j).card * h j ^ 3 ≤ V)
    (start : ∀ j, Bound (h j ^ 3) ((p j).sub (q j)) (a j))
    (approx : ∀ j, PhaseErrorBound (ref j) (nativePhaseEvolution (dt j) (p j) (n j)) (b j))
    (tail : Tendsto a atTop (𝓝 0)) (base : Tendsto b atTop (𝓝 0)) :
    let diff := fun j => (ref j).sub (nativePhaseEvolution (dt j) (q j) (n j))
    Tendsto (fun j => cost (h j ^ 3) (S j) (diff j).position) atTop (𝓝 0) ∧
    Tendsto (fun j => cost (h j ^ 3) (S j) (diff j).velocity) atTop (𝓝 0) := by
  have lim : Tendsto (fun j => V * b j + Real.exp (458*T) * a j) atTop (𝓝 0) := by
    simpa using (base.const_mul V).add (tail.const_mul (Real.exp (458*T)))
  have z (j : ℕ) := regional_transfer (hd j) (hu j) (start j) (n j) (time j)
    (approx j) (pow_nonneg (hh j) 3) (S j) (volume j)
  exact ⟨squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun j => (z j).1) lim,
    squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun j => (z j).2) lim⟩

/-! An obstruction with fixed data and a fixed spatial box.
The odd planes of the coarse lattice all become even on the finer lattice. -/

/-- Alternating profile equal to one on odd axial planes and zero on even planes. -/
def stripes (i : Site) : ℝ := if i.1 % 2 = 1 then 1 else 0

/-- Embed a triple at an odd first coordinate. -/
def oddSite (i : ℕ × ℕ × ℕ) : Site := (2 * (i.1 : ℤ) + 1, i.2.1, i.2.2)

/-- Double each integer coordinate for mesh comparison. -/
def doubled (i : Site) : Site := (2 * i.1, 2 * i.2.1, 2 * i.2.2)

/-- Odd-coordinate subset of the comparison box. -/
def strip (n : ℕ) : Finset Site :=
  ((Finset.range n) ×ˢ (Finset.range n) ×ˢ (Finset.range n)).image oddSite

/-- Volume-weighted discrepancy from the sampled reference. -/
def discrepancy (f : Location → ℝ) (h : ℝ) (S : Finset Site) :=
  cost (h^3) S (fun i => stripes i - f (corner h i))

private theorem odd_inj : Function.Injective oddSite := by
  intro i j eq
  simp [oddSite] at eq
  ext <;> omega

private theorem double_inj : Function.Injective doubled := by
  intro i j eq
  simp [doubled] at eq
  ext <;> omega

theorem stripe_gap (f : Location → ℝ) (n : ℕ) (pos : 0 < n) :
    1 ≤ discrepancy f (1 / n) (strip n) +
      8 * discrepancy f (1 / (2 * n)) ((strip n).image doubled) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast pos
  have card : (strip n).card = n*(n*n) := by
    simp [strip,Finset.card_image_of_injective _ odd_inj]
  have one : ∑ _i ∈ strip n, ((1 : ℝ)/n)^3 = 1 := by
    rw [Finset.sum_const,card,nsmul_eq_mul]
    push_cast
    field_simp
  unfold discrepancy cost
  rw [Finset.sum_image double_inj.injOn,Finset.mul_sum,← Finset.sum_add_distrib]
  refine one.symm.le.trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have a : stripes i = 1 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ite_eq_left (by simp [oddSite])
  have b : stripes (doubled i) = 0 := ite_eq_right (by simp [doubled])
  have loc : corner (1/(2*n)) (doubled i) = corner (1/n) i := by
    ext <;> simp [corner,doubled] <;> field_simp
  simp only [a,b,loc]
  have sc : 8 * ((1 : ℝ)/(2*n))^3 = (1/(n : ℝ))^3 := by ring
  rw [abs_mul,abs_mul,abs_of_pos (show (0 : ℝ)<(1/n)^3 by positivity),
    abs_of_pos (show (0 : ℝ)<(1/(2*n))^3 by positivity),← mul_assoc,sc,← mul_add]
  apply le_mul_of_one_le_right (by positivity)
  generalize f _ = x
  linarith [le_abs_self (1-x), neg_le_abs (0-x)]

/-- Even integrated convergence to a common sampled profile fails for
arbitrary bounded inputs. Both subsets lie over [0,2] x [0,1] x [0,1]. -/
theorem no_stripe_limit (f : Location → ℝ) :
    ¬ (Tendsto (fun n : ℕ => discrepancy f (1 / n) (strip n)) atTop (𝓝 0) ∧
       Tendsto (fun n : ℕ => discrepancy f (1 / (2 * n)) ((strip n).image doubled))
         atTop (𝓝 0)) := by
  rintro ⟨a,b⟩
  obtain ⟨n,hn,e⟩ := ((eventually_gt_atTop 0).and
    ((a.add (b.const_mul 8)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)+8*0 < 1)))).exists
  exact (stripe_gap f n hn).not_gt e

/-- Rectangular region containing both parities in the first coordinate. -/
def box (n : ℕ) : Finset Site :=
  ((Finset.range (2*n)) ×ˢ Finset.range n ×ˢ Finset.range n).image
    (fun i => ((i.1 : ℤ),(i.2.1 : ℤ),(i.2.2 : ℤ)))

/-- This is a fixed bounded initial field. -/
theorem bounded_stripes : UniformBound stripes 1 := by
  intro x
  unfold stripes
  split <;> norm_num

/-- Failure for the entire fixed observation box, not just two
subsequences of sampled subsets. -/
theorem box_obstruction (f : Location → ℝ) :
    ¬ Tendsto (fun n : ℕ => discrepancy f (1 / n) (box n)) atTop (𝓝 0) := by
  intro hyp
  have monotoneCost {S T : Finset Site} (sub : S ⊆ T) (h : ℝ) :
      discrepancy f h S ≤ discrepancy f h T :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)
  have sub (n : ℕ) : strip n ⊆ box n := by
    intro i hi
    obtain ⟨⟨x,y,z⟩,mem,rfl⟩ := Finset.mem_image.mp hi
    simp only [Finset.mem_product, Finset.mem_range] at mem
    apply Finset.mem_image.mpr
    exact ⟨(2*x+1,y,z),by simp; omega,by simp [oddSite]⟩
  have sub2 (n : ℕ) : (strip n).image doubled ⊆ box (2*n) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨⟨x,y,z⟩,mem,rfl⟩ := Finset.mem_image.mp hj
    simp only [Finset.mem_product, Finset.mem_range] at mem
    apply Finset.mem_image.mpr
    exact ⟨(2*(2*x+1),2*y,2*z),by simp; omega,by simp [oddSite,doubled]⟩
  have twice : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun n hn => by omega
  apply no_stripe_limit f
  refine ⟨squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun n => monotoneCost (sub n) _) hyp,?_⟩
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun n => monotoneCost (sub2 n) _) ?_
  simpa [Function.comp_def] using hyp.comp twice

end
end KleinGordonFormal.Integrated
