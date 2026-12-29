/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.BinaryEntropy
public import LeanPool.BeurlingHelson.WeakMeasureSelection

/-! # Entropy-based measure selection -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace EntropyMeasureSelection
open scoped BigOperators
open MeasureTheory WeakVarianceCore WeakSelectionCore WeakMeasureCore WeakMeasureSelection
    BinaryEntropy
variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- The real part of `z` if `b` is true, and the imaginary part otherwise. -/
def coord (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im

theorem coord_sub (b : Bool) (x y : ℂ) : coord b (x-y)=coord b x-coord b y := by
  cases b <;> simp [coord,Complex.sub_re,Complex.sub_im]

omit [DecidableEq τ] in
theorem coord_cmean (b : Bool) (p : τ → ℝ) (Z : τ → ℂ) :
    coord b (cmean p Z)=∑ t,p t*coord b (Z t) := by
  cases b <;> simp [coord,cmean_re,cmean_im]

omit [Fintype τ] [DecidableEq τ] in theorem coord_sq (b : Bool) (z : ℂ) :
    (coord b z)^2 ≤ Complex.normSq z := by
  cases b <;> simp [coord,Complex.normSq_apply,pow_two] <;> nlinarith

omit [DecidableEq τ] in
theorem coordinate_center (b : Bool) (p : τ → ℝ) (Z : τ → ℂ) (hp1 : ∑ i, p i = 1) :
    ∑ i,p i*coord b (Z i-cmean p Z)=0 := by
  simp_rw [coord_sub,mul_sub]
  rw [Finset.sum_sub_distrib, ←coord_cmean, ←Finset.sum_mul,hp1,one_mul,sub_self]

omit [DecidableEq τ] in
theorem coordinate_variance (p : τ → ℝ) (Z : τ → ℂ) :
    variance p Z = (∑ i,p i*(coord true (Z i-cmean p Z))^2) +
      ∑ i,p i*(coord false (Z i-cmean p Z))^2 := by
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [coord,Complex.normSq_apply,pow_two]
  ring

omit [Fintype τ] in
theorem uniform_mass_inter (S A : Finset τ) :
    BinaryEntropy.mass (uniformOn S) A = ((S∩A).card:ℝ)/(S.card:ℝ) := by
  classical
  unfold BinaryEntropy.mass uniformOn
  rw [←Finset.sum_filter]
  have he : A.filter (fun t => t∈S)=S∩A := by ext t; simp [and_comm]
  rw [he]
  simp [div_eq_mul_inv]

omit [Fintype τ] in
theorem true_child (S A : Finset τ) : child S (fun t => decide (t∈A)) true=S∩A := by
  ext t
  simp [child]

omit [Fintype τ] in
theorem bool_image_full (S A : Finset τ) (hS : S.Nonempty)
    (q : ℝ) (hq : q = BinaryEntropy.mass (uniformOn S) A) (hq0 : 0 < q) (hq1 : q < 1) :
    S.image (fun t => decide (t∈A)) = (Finset.univ : Finset Bool) := by
  rw [hq,uniform_mass_inter] at hq0 hq1
  apply Finset.eq_univ_of_forall
  intro b
  cases b with
  | false =>
    by_contra h
    have hsub : S⊆A := by
      intro t ht
      by_contra hn
      exact h (Finset.mem_image.mpr ⟨t,ht,by simp [hn]⟩)
    rw [Finset.inter_eq_left.mpr hsub,div_self (by exact_mod_cast hS.card_ne_zero)] at hq1
    linarith
  | true =>
    have hne : (S∩A).Nonempty := by
      apply Finset.card_pos.mp
      by_contra hn
      have hz : (S∩A).card=0 := by omega
      simp [hz] at hq0
    obtain ⟨t,ht⟩ := hne
    exact Finset.mem_image.mpr ⟨t,(Finset.mem_inter.mp ht).1,by simp [(Finset.mem_inter.mp ht).2]⟩

omit [Fintype τ] in theorem image_bool_sum (S A : Finset τ)
    (_hfull : S.image (fun t => decide (t ∈ A)) = Finset.univ)
    (F : ↥(S.image (fun t => decide (t ∈ A))) → ℝ)
    (bt bf : ↥(S.image (fun t => decide (t ∈ A))))
    (hbt : bt.val = true) (hbf : bf.val = false) :
    (∑ b,F b)=F bt+F bf := by
  classical
  have hn : bt≠bf := by
    intro he; have hh := congrArg Subtype.val he
    rw [hbt,hbf] at hh
    simp at hh
  have he : (Finset.univ : Finset ↥(S.image (fun t => decide (t∈A))))={bt,bf} := by
    ext b
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    cases hb : b.val
    · exact Or.inr (Subtype.ext (hb.trans hbf.symm))
    · exact Or.inl (Subtype.ext (hb.trans hbt.symm))
  rw [he,Finset.sum_pair hn]

section Actual
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

omit [DecidableEq τ] in
private theorem meanM (p : τ → ℝ) (a : τ → X → ℂ)
    (ham : ∀ t, Measurable (a t)) : Measurable (vecMean p a) := by
  unfold vecMean cmean
  exact Finset.measurable_sum _ (fun t _ => measurable_const.mul (ham t))

theorem actual_entropy_split (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (M α : ℝ) (hM : 0 < M) (hα : 0 < α)
    (hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t))
    (ha : ∀ t x, ‖a t x‖ ≤ 1)
    (hbad : ¬mweak μ (uniformOn S) a (α^2)) :
    ∃ T : Finset τ,T.Nonempty ∧ T ⊂ S ∧
      Real.log ((S.card:ℝ)/(T.card:ℝ))≤(16*M/α^2)*
        (menergy μ (vecMean (uniformOn T) a)-menergy μ (vecMean (uniformOn S) a)) := by
  classical
  rw [mweak_iff_variance μ _ _ _ ham ha (uniformOn_nonneg _) (uniformOn_sum _ hS)] at hbad
  push Not at hbad
  obtain ⟨h,hhm,hh,hvar⟩ := hbad
  let p := uniformOn S
  let Z := fun t => mlin μ h (a t)
  let Z0 := cmean p Z
  have hp : ∀ t,0≤p t := uniformOn_nonneg S
  have hp1 : ∑ t,p t=1 := uniformOn_sum S hS
  obtain ⟨b,hb⟩ : ∃ b : Bool, α^2/2 < ∑ i,p i*(coord b (Z i-Z0))^2 := by
    by_contra! H
    have h := coordinate_variance p Z
    change α^2 < variance p Z at hvar
    linarith [H true,H false]
  let u := fun i => coord b (Z i-Z0)
  let V := ∑ i,p i*(u i)^2
  have hV : 0<V := by dsimp [V,u]; nlinarith [sq_nonneg α]
  have hcenter : ∑ i,p i*u i=0 := coordinate_center b p Z hp1
  let B := ∑ i,|u i|
  have hB : 0≤B := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hbounded (i : τ) : |u i|≤B := Finset.single_le_sum (fun j _ => abs_nonneg (u j))
      (Finset.mem_univ i)
  obtain ⟨sgn,t,k,hsgn,ht,hcut⟩ := dyadic_tail_cut p u hp hp1 hcenter V hV rfl B hB hbounded
  let A := tail (fun i => sgn*u i) t
  let q := BinaryEntropy.mass p A
  change 0<q ∧ q<1 ∧ (1:ℝ)≤2^k*q ∧ V*((k:ℝ)+2)/8≤t^2 at hcut
  obtain ⟨hq0,hq1,hdyad,hthr⟩ := hcut
  let bin : τ → Bool := fun i => decide (i∈A)
  have hfull : S.image bin=Finset.univ := bool_image_full S A hS q rfl hq0 hq1
  let bt : ↥(S.image bin) := ⟨true,by rw [hfull]; simp⟩
  let bf : ↥(S.image bin) := ⟨false,by rw [hfull]; simp⟩
  let Q := childProb S bin
  let P := fun j : ↥(S.image bin) => uniformOn (child S bin j.val)
  let m := fun j : ↥(S.image bin) => vecMean (P j) a
  let E := fun j : ↥(S.image bin) => menergy μ (m j)
  let parent := menergy μ (vecMean p a)
  have hQ : ∀ j,0≤Q j := childProb_nonneg S bin
  have hQ1 : ∑ j,Q j=1 := childProb_sum S hS bin
  have hQt : Q bt=q := by
    change ((child S bin true).card:ℝ)/(S.card:ℝ)=q
    rw [true_child]
    exact (uniform_mass_inter S A).symm
  have hQf : Q bf=1-q := by
    have h := image_bool_sum S A hfull Q bt bf rfl rfl
    rw [hQ1,hQt] at h
    linarith
  have hPs (j : ↥(S.image bin)) : ∑ i,P j i=1 :=
    uniformOn_sum _ (child_nonempty S bin j)
  have hP (j : ↥(S.image bin)) (i : τ) : 0≤P j i := uniformOn_nonneg _ _
  have hmean : vecMean Q m=vecMean p a := by
    change vecMean Q (fun j => vecMean (P j) a)=vecMean p a
    rw [←vecMean_joint Q P (fun _ => a)]
    funext x
    exact child_joint_mean S hS bin (fun i => a i x)
  have hm (j : ↥(S.image bin)) : Measurable (m j) := meanM (P j) a ham
  have hmb (j : ↥(S.image bin)) (x : X) : ‖m j x‖≤1 :=
    vecMean_bound (P j) a (hP j) (hPs j) ha x
  have hzmean : cmean Q (fun j => mlin μ h (m j))=Z0 := by
    rw [←mlin_mean μ h Q m hhm hh hm hmb,hmean,mlin_mean μ h p a hhm hh ham ha]
  have hvtrue : t≤∑ i,P bt i*(sgn*u i) := by
    calc
      t = ∑ i,P bt i*t := by rw [←Finset.sum_mul,hPs bt,one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i∈child S bin true
        · have hia : i∈A := by rw [true_child] at hi; exact (Finset.mem_inter.mp hi).2
          have hti : t≤sgn*u i := (Finset.mem_filter.mp hia).2
          exact mul_le_mul_of_nonneg_left hti (hP bt i)
        · have hz : P bt i=0 := by simp [P,bt,uniformOn,hi]
          rw [hz,zero_mul,zero_mul]
  have htrue : (∑ i,P bt i*(sgn*u i))=sgn*coord b (mlin μ h (m bt)-Z0) := by
    calc
      _ = sgn*(∑ i,P bt i*coord b (Z i-Z0)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by
        simp_rw [coord_sub,mul_sub]
        rw [Finset.sum_sub_distrib,←coord_cmean,←Finset.sum_mul,hPs bt,one_mul,
          ←mlin_mean μ h (P bt) a hhm hh ham ha]
        simp only [m]
        ring
  have htest : t^2≤Complex.normSq (mlin μ h (m bt)-Z0) := by
    rw [htrue] at hvtrue
    have hh' : t^2≤(sgn*coord b (mlin μ h (m bt)-Z0))^2 :=
      (sq_le_sq₀ ht.le (ht.le.trans hvtrue)).mpr hvtrue
    rcases hsgn with hsgn|hsgn
    · rw [hsgn,one_mul] at hh'
      exact hh'.trans (coord_sq b _)
    · rw [hsgn,neg_one_mul,neg_sq] at hh'
      exact hh'.trans (coord_sq b _)
  let f : ↥(S.image bin) → ℝ := fun j => Q j*Complex.normSq (mlin μ h (m j)-Z0)
  have hf : ∀ j,0≤f j := fun j => mul_nonneg (hQ j) (Complex.normSq_nonneg _)
  have hfbt : q*t^2≤f bt := by
    change q*t^2≤Q bt*Complex.normSq (mlin μ h (m bt)-Z0)
    rw [hQt]
    exact mul_le_mul_of_nonneg_left htest hq0.le
  have hsum : f bt≤∑ j,f j := Finset.single_le_sum (f:=f) (fun j _ => hf j) (Finset.mem_univ bt)
  have hvareq : variance Q (fun j => mlin μ h (m j)) = ∑ j,f j := by
    unfold variance f
    rw [hzmean]
  have hvarLower : q*t^2≤variance Q (fun j => mlin μ h (m j)) := by
    rw [hvareq]
    exact hfbt.trans hsum
  have hgain := measure_test_variance_gain μ h Q m M hμM hhm hh hQ hQ1 hm hmb
  rw [hmean] at hgain
  have hΔ : q*t^2≤M*((∑ j,Q j*E j)-parent) := hvarLower.trans hgain
  have hD : 0≤(∑ j,Q j*E j)-parent := by
    apply nonneg_of_mul_nonneg_right _ hM
    rw [mul_comm]
    exact (mul_nonneg hq0.le (sq_nonneg t)).trans (by simpa [mul_comm] using hΔ)
  have hH := binary_entropy_price q V t k hq0 hq1 hV hdyad hthr
  have hV' : α^2/2<V := hb
  have hprice : binaryEntropy q≤(16*M/α^2)*((∑ j,Q j*E j)-parent) := by
    calc
      _ ≤ 8/V*(q*t^2) := hH
      _ ≤ 8/V*(M*((∑ j,Q j*E j)-parent)) :=
        mul_le_mul_of_nonneg_left hΔ (by positivity)
      _ = (8/V*M)*((∑ j,Q j*E j)-parent) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hD
        have he : 8/V≤16/α^2 := by
          apply (div_le_div_iff₀ hV (sq_pos_of_pos hα)).2
          linarith
        calc
          _ ≤ (16/α^2)*M := mul_le_mul_of_nonneg_right he hM.le
          _ = _ := by ring
  have hent : ∑ j,Q j*(-Real.log (Q j))=binaryEntropy q := by
    rw [image_bool_sum S A hfull _ bt bf rfl rfl,hQt,hQf]
    unfold binaryEntropy
    ring
  have hprice' : (∑ j,Q j*(-Real.log (Q j))) ≤
      ∑ j,Q j*((16*M/α^2)*(E j-parent)) := by
    rw [hent]
    have he : (∑ j,Q j*((16*M/α^2)*(E j-parent))) =
        (16*M/α^2)*((∑ j,Q j*E j)-parent) := by
      calc
        _ = ∑ j,(16*M/α^2)*(Q j*(E j-parent)) := by
          apply Finset.sum_congr rfl; intro j _; ring
        _ = _ := by
            rw [←Finset.mul_sum]
            congr 1
            simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hQ1,one_mul]
    rw [he]
    exact hprice
  obtain ⟨j,hj,hjprice⟩ := exists_priced_child Q E parent (16*M/α^2) hQ hQ1 hprice'
  let T := child S bin j.val
  have hT : T.Nonempty := child_nonempty S bin j
  have hsub : T⊆S := Finset.filter_subset _ _
  have hqj : Q j<1 := by
    cases hjv : j.val
    · have he : j=bf := Subtype.ext hjv
      rw [he,hQf]
      linarith
    · have he : j=bt := Subtype.ext hjv
      rw [he,hQt]
      exact hq1
  have hss : T⊂S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
    intro he
    change ((T.card:ℝ)/(S.card:ℝ))<1 at hqj
    rw [he,div_self (by exact_mod_cast hS.card_ne_zero)] at hqj
    linarith
  have hlog : Real.log ((S.card:ℝ)/(T.card:ℝ))=-Real.log (Q j) := by
    change Real.log ((S.card:ℝ)/(T.card:ℝ))=-Real.log ((T.card:ℝ)/(S.card:ℝ))
    rw [show (S.card:ℝ)/(T.card:ℝ)=((T.card:ℝ)/(S.card:ℝ))⁻¹ by field_simp,Real.log_inv]
  exact ⟨T,hT,hss,by rw [hlog]; exact hjprice⟩

/-- Actual finite positive measure weak selection without the logarithmic loss.
This is the same model as the previous explicit binned selection, now
with a single binary entropy price and a logarithmic greedy path. -/
theorem actual_entropy_selection (a : τ → X → ℂ) (S : Finset τ) (hS : S.Nonempty)
    (M α : ℝ) (hM : 1 ≤ M) (hα : 0 < α)
    (hμM : μ.real Set.univ ≤ M) (ham : ∀ t, Measurable (a t))
    (ha : ∀ t x, ‖a t x‖ ≤ 1) :
    ∃ T : Finset τ,T.Nonempty ∧ T⊆S ∧ mweak μ (uniformOn T) a (α^2) ∧
      Real.exp (-16*M^2/α^2) ≤ (T.card:ℝ)/(S.card:ℝ) := by
  classical
  let E : Finset τ → ℝ := fun T => menergy μ (vecMean (uniformOn T) a)
  let good : Finset τ → Prop := fun T => mweak μ (uniformOn T) a (α^2)
  let C : ℝ := 16*M/α^2
  have hC : 0≤C := by dsimp [C]; positivity
  have hM' : 0<M := by linarith
  have hE : ∀ T : Finset τ,0≤E T ∧ E T≤M := by
    intro T
    refine ⟨menergy_nonneg μ _,?_⟩
    by_cases hn : T.Nonempty
    · exact menergy_bound μ _ M hμM (meanM (uniformOn T) a ham)
        (vecMean_bound (uniformOn T) a (uniformOn_nonneg _) (uniformOn_sum T hn) ha)
    · have he : T=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have hu : vecMean (uniformOn T) a=fun _=>0 := by
        funext x
        simp [he,vecMean,cmean,uniformOn]
      dsimp [E]
      rw [hu]
      simp [menergy]
      linarith
  have step (T : Finset τ) (hT : T.Nonempty) (hbad : ¬good T) :
      ∃ U : Finset τ,U.Nonempty ∧ U⊂T ∧ Real.log ((T.card:ℝ)/(U.card:ℝ))≤C*(E U-E T) :=
    actual_entropy_split μ a T hT M α hM' hα hμM ham ha hbad
  obtain ⟨T,hT,hsub,hg,hprice⟩ := entropy_descent_fraction good E C M hC hE step S hS
  have he : -C*M = -16*M^2/α^2 := by dsimp [C]; ring
  rw [he] at hprice
  exact ⟨T,hT,hsub,hg,hprice⟩

end Actual
end EntropyMeasureSelection


end
end FourierBank
