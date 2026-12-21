/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzmUniformMarks

/-! From the global uniform mark pushforward to the probability of actual
complete-duration rectangles. No moment matching, no spacing restriction. -/

@[expose] public section
noncomputable section

namespace A62U12.Ideal
open A62U12.Bridge A62U12.Family A62U12.Mark A62U12.Accuracy MeasureTheory Set
open scoped ENNReal NNReal
/-- Unit-rate exponential distribution on nonnegative durations. -/
def expLaw : Measure ℝ≥0 := clockVol.withDensity (lift age)
theorem dwell_pool (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (b : Bool)
    (E : Set ℝ≥0) (hE : MeasurableSet E) :
    (∑ m : alphabet k b,(Fintype.card (alphabet k b):ℝ≥0∞)⁻¹*dwell k c hc b m E)=expLaw E := by
  let u := s2 k c hc b
  let : MeasurableSpace (alphabet k b) := ⊤
  have : MeasurableSingletonClass (alphabet k b) := ⟨fun _ => trivial⟩
  have hp (m : alphabet k b) : 0<target u.g m := (minMass_pos k).trans_le (u.low m)
  have mF (m : alphabet k b) : Measurable (fun t => rawVisit u (m,t)) :=
    ENNReal.measurable_ofReal.comp ((cond_meas u.meas m).comp measurable_coe_nnreal_real)
  have e (m : alphabet k b) : ENNReal.ofReal (target u.g m)=(Fintype.card
    (alphabet k b):ℝ≥0∞)⁻¹ := by
    rw [s2_cal];simp [unif,
        ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨m⟩ :
        0<(Fintype.card (alphabet k b):ℝ))]
  change (∑ m, _*(clockVol.withDensity (fun t => rawVisit u (m,t))) E)=_
  simp only [expLaw,withDensity_apply _ hE,←lintegral_const_mul _ (mF _)]
  rw [←lintegral_finsetSum Finset.univ (f:=fun m t => (Fintype.card
    (alphabet k b):ℝ≥0∞)⁻¹*rawVisit u (m,t)) (fun m _ => measurable_const.mul (mF m))]
  apply lintegral_congr;intro t
  simpa only [e,rawVisit] using pool_cond u.prob hp t
theorem finite_fair_product {I J X Y : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Nonempty X]
    (f : I → X → ℝ≥0∞) (g : J → Y → ℝ≥0∞) :
    (∫⁻ v : (I → X) × (J → Y), (∏ i, f i (v.1 i)) * (∏ j, g j (v.2 j)) ∂fair _) =
      (∏ i, ∑ x, (Fintype.card X : ℝ≥0∞)⁻¹ * f i x) *
        (∏ j, ∑ y, (Fintype.card Y : ℝ≥0∞)⁻¹ * g j y) := by
  classical
  rw [lintegral_fintype, Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul]
  simp only [Fintype.sum_prod_type, Finset.mul_sum, fair_atom, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Nat.cast_mul,
    Nat.cast_pow]
  apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
  have hn : (Fintype.card X : ℝ≥0∞) ^ (Fintype.card I) ≠ 0 := by positivity
  rw [ENNReal.mul_inv (Or.inl hn) (Or.inl (ENNReal.pow_ne_top (by simp)))]
  simp only [ENNReal.inv_pow]; ac_rfl
/-- Embed the integer sites as duration coordinates with one fixed phase. -/
def indexEmb (b : Bool) : ℤ ↪ Ix := ⟨(b,·),fun _ _ e => congrArg Prod.snd e⟩
/-- Union of selected word-phase and parity-phase indices. -/
def selected (A S : Finset ℤ) := A.map (indexEmb false) ∪ S.map (indexEmb true)
theorem selected_prod {X : Type*} [CommMonoid X] (A S : Finset ℤ) (F : Ix → X) :
    (∏ i ∈ selected A S,F i)=(∏ a : A,F (false,a))*(∏ s : S,F (true,s)) := by
  have sep : Disjoint (A.map (indexEmb false)) (S.map (indexEmb true)) := by
    apply Finset.disjoint_left.mpr;intro p hp hq;obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨s,_,bad⟩ := Finset.mem_map.mp hq;exact Bool.noConfusion (congrArg Prod.fst bad)
  rw [selected,Finset.prod_union sep,Finset.prod_map,Finset.prod_map]
  change (∏ x ∈ A,F (false,x))*(∏ x ∈ S,F (true,x))=(∏ a ∈ A.attach,F
    (false,a.val))*(∏ s ∈ S.attach,F (true,s.val))
  rw [Finset.prod_attach A (fun a => F (false,a)),Finset.prod_attach S (fun s => F (true,s))]
theorem camouflage (k : ℕ) (c : ℝ) (hc : Real.log (3 / 2) ≤ c) (A S : Finset ℤ)
    (size : S = ∅ ∨ A.card < 2 * (k + 1)) (E : Ix → Set ℝ≥0) (mE : ∀ i, MeasurableSet (E i)) :
    indexed k c hc (((selected A S) : Set Ix).pi E) = ∏ i ∈ selected A S, expLaw (E i) := by
  have uniflaw : (iid k).map (observe k S A) = fair _ := by
    rcases size with rfl | h
    · exact only_a_marks k A
    · exact uniform_marks k S A h
  let f (i : A) (x : Word k) := dwell k c hc false x (E (false, i))
  let g (j : S) (x : F₂) := dwell k c hc true x (E (true, j))
  let H (v : (A → Word k) × (S → F₂)) := (∏ i, f i (v.1 i)) * (∏ j, g j (v.2 j))
  have e (w : Env k) : (∏ i ∈ selected A S, siteLaw k c hc w i (E i)) = H (observe k S A w) := by
    rw [selected_prod];
    dsimp only [siteLaw, mark, readMark, observe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, H, f,
      g]
    simp only [buffer_center]; rfl
  rw [indexed_rectangle _ _ _ _ _ (fun i _ => mE i)]; simp_rw [e]
  rw [← lintegral_map (measurable_of_countable H) (observe_meas ..), uniflaw]
  change (∫⁻ v : (A → Word k) × (S → F₂), (∏ i, f i (v.1 i)) * (∏ j, g j (v.2 j)) ∂fair _) = _
  rw [finite_fair_product, selected_prod]
  exact
    congrArg₂ (· * ·) (Finset.prod_congr rfl (fun i _ => dwell_pool k c hc false _ (mE _)))
      (Finset.prod_congr rfl (fun j _ => dwell_pool k c hc true _ (mE _)))
end A62U12.Ideal
