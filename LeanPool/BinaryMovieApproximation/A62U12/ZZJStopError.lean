/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZISmoothSampler

/-! Dominating each true noisy stop, charging the true clean hard-stop
threshold event plus the start/decision/mark exceptions. -/

@[expose] public section
noncomputable section
namespace A62U12.Mark
open A62U12.Accuracy A62U12.Physical
open scoped NNReal
/-- The output is unchanged between readings that cross none of the specified thresholds. -/
def Cells (D : Finset ℝ) (g : ℝ → ℝ) :=
  ∀ t r, (∀ z∈D, ¬bad t z 0 r) → g r=g t
/-- A concrete right-continuous convention with arbitrary rows or scalar
observables on the intervals. Left/right threshold touches are paid by CP6. -/
theorem threshold_cells (D : Finset ℝ) (f : Finset ℝ → ℝ) :
    Cells D (fun r => f (D.filter fun z => z≤r)) := by
  intro t r h; apply congrArg f; ext z; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hz,x⟩
  · exact ⟨hz,by by_contra! y; apply h z hz; left; exact ⟨y.le,by linarith⟩⟩
  · exact ⟨hz,by by_contra! y; apply h z hz; right; exact ⟨x,by linarith⟩⟩
/-- Use zero crossing tolerance on the last level and the supplied tolerance elsewhere. -/
def margin (last : Bool) (a : ℝ) := if last then 0 else a
/-- Continuation error charged only on nonterminal levels. -/
def due (last : Bool) (v u : ℝ) := if last then 0 else |v-u|
private theorem margin_bad {last D a t r z} (ng : hard last D a r = false) (hz : z ∈ D) (h :
    bad t z 0 r) :
    bad t z (margin last a) r := by
  cases last
  · have gap : a < |r-z| := lt_of_not_ge (fun le => by
      have b : gate D a r := ⟨z,hz,le⟩
      simp [hard,b] at ng)
    change bad t z a r
    rcases h with ⟨l,m⟩|⟨l,m⟩
    · rw [abs_of_nonneg (by linarith : 0≤r-z)] at gap; exact Or.inl ⟨l,by linarith⟩
    · rw [abs_of_nonpos (by linarith : r-z≤0)] at gap; exact Or.inr ⟨l,by linarith⟩
  · exact h
private theorem plain_bound {D : Finset ℝ} {g : ℝ → ℝ} (hc : Cells D g)
    (hg : ∀ r, UnitI (g r)) (last : Bool) (a t v r : ℝ) :
    |plain last D a g v r - g t| ≤
      due last v (g t) + ∑ z ∈ D, bit (bad t z (margin last a) r) := by
  have sum0 :=
    Finset.sum_nonneg (s := D) (fun z _ => (bit_range (bad t z (margin last a) r)).1)
  have d0 : 0 ≤ due last v (g t) := by cases last <;> simp [due]
  cases e : hard last D a r with
  | true =>
    have n : last = false := by cases last <;> simp_all [hard]
    subst last; simp only [plain, e, ite_true, due, Bool.false_eq_true, ite_false];
    linarith only [sum0]
  | false =>
    simp only [plain, e, Bool.false_eq_true, ite_false]
    by_cases eq : g r = g t
    · rw [eq, sub_self, abs_zero]; exact add_nonneg d0 sum0
    · have existsZ : ∃ z ∈ D, bad t z 0 r := by by_contra! no; exact eq (hc _ _ no)
      obtain ⟨z, hz, b⟩ := existsZ
      have b' := margin_bad e hz b
      have h :=
        Finset.single_le_sum (s := D) (fun z _ => (bit_range (bad t z (margin last a) r)).1)
          hz
      rw [show bit (bad t z (margin last a) r) = 1 by simp [bit, b']] at h
      have u : |g r - g t| ≤ 1 :=
        abs_le.mpr ⟨by linarith [(hg r).1, (hg t).2], by linarith [(hg r).2, (hg t).1]⟩
      linarith
/-- Sum the threshold-crossing probabilities at one level using its applicable margin. -/
def charge (B J i : ℕ) (D : Finset ℝ) (t : ℝ≥0) (last : Bool) :=
  ∑ z ∈ D, crossing (B*4^i) (4^i) t z (margin last (width J i))
private theorem finite_charge (B J i : ℕ) (t : ℝ≥0) (D : Finset ℝ) (last : Bool) :
    mean (atom B i t) (fun s => ∑ z ∈ D, bit (bad t z (margin last (width J i)) (value B i s))) =
      charge B J i D t last := by
  unfold mean charge; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [atom_event]; unfold E crossing; simp only [endpoint_reading,readR,bit]
theorem step_bound (B J i : ℕ) (t : ℝ≥0) {D : Finset ℝ} (last : Bool) {p v : ℝ} {g : ℝ → ℝ}
    (hp : UnitI p) (hg : ∀ r, UnitI (g r)) (hv : UnitI v) (hc : Cells D g) :
    |step B J i t D last p g v-g t| ≤ due last v (g t)+3*d (4*J)+charge B J i D t last := by
  let w := d (4*J); have hw : UnitI w := ⟨(d_pos _).le,d_one _⟩
  let a := width J i
  let F (s : Site B i) := test last D a w p g v (value B i s)
  have hF s : UnitI (F s) := mix_unit (pass_unit hw ..) (mix_unit hw (hg _) hp) hv
  have comp : step B J i t D last p g v =
      mix w (mean (atom B i t) F) (mean (offset B i t) F) := by
    change ∑ s, ((1-w)*atom B i t s+w*offset B i t s)*F s = _
    simp only [mix,mean,add_mul,mul_assoc,Finset.sum_add_distrib,←Finset.mul_sum]
  have noise := mix_error hw (mean_unit (atom_law B i t) hF) (mean_unit (offset_law B i t) hF)
  have point s : |F s-g t| ≤ (2*w+due last v (g t))+
      ∑ z∈D,bit (bad t z (margin last a) (value B i s)) := by
    have h := test_near hw hp hv hg last D a (value B i s)
    have b := plain_bound hc hg last a t v (value B i s)
    exact (abs_sub_le _ (plain last D a g v
      (value B i s)) _).trans (by dsimp [F];linarith only [h,b])
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun s _ => mul_le_mul_of_nonneg_left (point s)
    ((atom_law B i t).1 s))
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,(atom_law B i t).2,one_mul] at sum
  have ch := finite_charge B J i t D last
  have gap := mean_fluct (f:=F) (atom_law B i t) (g t)
  rw [comp]
  apply (abs_sub_le _ (mean (atom B i t) F) _).trans
  change _ ≤ due last v (g t)+3*w+charge B J i D t last
  unfold mean at ch gap noise ⊢; dsimp only [a] at sum; dsimp only at gap ch
  linarith only [noise,sum,ch,gap]
theorem raw_point (B J : ℕ) (t : ℝ≥0) {D : Finset ℝ} {p : ℝ} {g : ℝ → ℝ}
    (hp : UnitI p) (hg : ∀ r, UnitI (g r)) (hc : Cells D g) :
    |raw B J t D p g-g t| ≤ ((J:ℝ)+1)*3*d (4*J)+
      (∑ i ∈ Finset.range J,charge B J i D t false)+charge B J J D t true := by
  have hw : UnitI (d (4*J)) := ⟨(d_pos _).le,d_one _⟩
  have valid i last v (h : UnitI v) : UnitI (step B J i t D last p g v) :=
    mean_unit (mixed_law ..) (fun _ => mix_unit (pass_unit hw ..) (mix_unit hw (hg _) hp) h)
  have pr (k : ℕ) (v : ℝ) (hv : UnitI v) : |chain B J t D p g k v-g t|≤
      |v-g t|+(k:ℝ)*3*d (4*J)+∑ i ∈ Finset.range k, charge B J i D t false := by
    induction k generalizing v with
    | zero => simp [chain]
    | succ k ih =>
      have s := step_bound B J k t false hp hg hv hc
      simp only [due,Bool.false_eq_true,ite_false] at s
      have b := ih _ (valid k false v hv)
      simp only [chain,Finset.sum_range_succ,Nat.cast_succ]; linarith only [s,b]
  have pr' := pr J _ (valid J true p hp)
  have b := step_bound B J J t true hp hg hp hc
  simp only [due,ite_true,zero_add] at b
  unfold raw; linarith only [pr',b]
end A62U12.Mark
