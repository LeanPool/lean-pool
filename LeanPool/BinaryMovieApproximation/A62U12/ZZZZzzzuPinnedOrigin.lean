/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzztStencilFlanks

/-! A guarded center searched for during (0,u] must be the *next*
entrance from the containing A. Integrating over the actual suspension
offset cancels length bias and gives the factor u exactly. -/

@[expose] public section
noncomputable section


namespace A62U12.Ideal
open MeasureTheory Set Real
open scoped ENNReal NNReal
/-- Flatten a phase-and-cycle coordinate into its alternating integer slot. -/
def atIx (i : Ix) : ℤ := 2*i.2+(if i.1 then 1 else 0)
/-- Unpack a sequence of alternating lengths into phase-and-cycle coordinates. -/
def uncenter (v : Lengths) : Holds := fun i => v (atIx i)
theorem uncenter_meas : Measurable uncenter := Measurable.of_eval (fun i => measurable_pi_apply
    (atIx i))
theorem cancel_center (v : Holds) : uncenter (center false v)=v := by
  funext i;apply congrArg v
  rcases i with ⟨b, i⟩
  cases b <;> apply Prod.ext
  case true.snd =>
    have arithmetic : (2 * i + 1) / 2 = i := by omega
    simpa [slot, atIx] using arithmetic
  all_goals simp [slot, atIx]
/-- Length sequences whose specified slots meet the central and exterior duration bins. -/
def specified (k : ℕ) (u v z : ℝ) (J : Set ℝ≥0) : Set Lengths := uncenter ⁻¹' flankRect k u v z J
theorem specified_meas (k u v z) {J : Set ℝ≥0} (mJ : MeasurableSet J) : MeasurableSet
    (specified k u v z J) :=
  (flank_meas k u v z mJ).preimage uncenter_meas
theorem preceding_long (k u v z J) {s : Lengths} (h : s ∈ specified k u v z J) : u<(s 0:ℝ) := by
  have mem : (false,(0:ℤ))∈selected (flankA k) (insert 0 (flankB k)) := by
    apply Finset.mem_union_left;apply Finset.mem_map.mpr;refine ⟨0,?_,rfl⟩;simp [flankA];omega
  have e := h (false,0) mem
  change uncenter s (false,0)∈gateCells u v z J (false,0) at e
  simpa [uncenter,atIx,gateCells,times] using e.1
/-- Origins with an admissible length sequence and at most `u` time left in interval zero. -/
def rooted (u : ℝ) (E : Set Lengths) : Set OriginSpace :=
  {p | p.1∈E ∧ (p.1 0:ℝ)-p.2≤u}
theorem rooted_meas (u : ℝ) {E : Set Lengths} (mE : MeasurableSet E) : MeasurableSet (rooted u E) :=
  (mE.preimage measurable_fst).inter (measurableSet_le ((measurable_coe_nnreal_real.comp
    ((measurable_pi_apply 0).comp measurable_fst)).sub measurable_snd) measurable_const)
theorem residual_strip (k c hc) {E : Set Lengths} (mE : MeasurableSet E) {u : ℝ} (_hu : 0 ≤ u)
    (guard : ∀ s ∈ E, u ≤ (s 0 : ℝ)) :
    ordinary k c hc false (rooted u E)=ENNReal.ofReal u * atCross k c hc false E := by
  classical
  rw [ordinary,Measure.restrict_apply (rooted_meas u mE),Measure.prod_apply
    ((rooted_meas u mE).inter inside_meas)]
  have H (s : Lengths) : volume (Prod.mk s ⁻¹'
    (rooted u E ∩ inside)) = E.indicator (fun _ => ENNReal.ofReal u) s := by
    by_cases h : s∈E
    · rw [indicator_of_mem h]
      have le := guard s h
      have eq : Prod.mk s ⁻¹' (rooted u E ∩ inside)=Ico ((s 0:ℝ)-u) (s 0) ∩ Ioi 0 := by
        ext a;change ((s∈E ∧ (s 0:ℝ)-a≤u) ∧ 0<a ∧ a<(s 0:ℝ)) ↔ (_ ∧ _) ∧ _
        simp only [h,true_and,mem_Ioi];constructor
        · rintro ⟨h1,h2,h3⟩;exact ⟨⟨by linarith,h3⟩,h2⟩
        · rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨by linarith,h3,h2⟩
      rw [eq]
      have ae : Ico ((s 0:ℝ)-u) (s 0) ∩ Ioi 0 =ᵐ[volume] Ico ((s 0:ℝ)-u) (s 0) := by
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ:=volume) (0:ℝ))] with a ha
        have n : a≠0 := ha;constructor
        · exact fun x => x.1
        · intro x;exact ⟨x,lt_of_le_of_ne (by linarith [x.1]) n.symm⟩
      rw [measure_congr ae,Real.volume_Ico];congr 1;ring
    · have eq : Prod.mk s ⁻¹' (rooted u E ∩
      inside)=∅ := by ext a;change ((s∈E ∧ _) ∧ _) ↔ False;simp [h]
      simp [eq,h]
  simp_rw [H];rw [lintegral_indicator mE, setLIntegral_const]
theorem ordinary_flanks (k c hc u v z) (hu : 0 ≤ u) (hv : v ≤ A62U12.Family.threshold (2 ^ (k +
    1)) 1)
    (hz : z ≤ A62U12.Family.lo c)
    (J : Set ℝ≥0) (mJ : MeasurableSet J) :
    ordinary k c hc false (rooted u (specified k u v z J))=
      ENNReal.ofReal u*(theta k u v z*dwell k c hc true (0:ZMod 2) J) := by
  rw [residual_strip _ _ _ (specified_meas _ _ _ _ mJ) hu (fun _ hs =>
    (preceding_long _ _ _ _ _ hs).le),
    atCross,Measure.map_apply (center_meas _) (specified_meas _ _ _ _ mJ)]
  have eq : center false ⁻¹' specified k u v z J=flankRect k u v z J := by
    ext s;change (uncenter (center false s)∈flankRect k u v z J) ↔ _;rw [cancel_center]
  rw [eq,flank_law _ _ _ _ _ _ hv hz J mJ]
end A62U12.Ideal
