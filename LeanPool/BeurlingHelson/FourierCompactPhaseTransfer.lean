/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCharacterQuotient
public import LeanPool.BeurlingHelson.FourierTorusNearUnit
public import LeanPool.BeurlingHelson.FourierCountableEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Algebra.GroupWithZero.Action.Regular

/-! # Phase oscillation transfer from dense lines -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCompactPhaseTransfer
open UnitAddTorus FourierCharacterQuotient FourierCharacterLine FourierTorusNearUnit
open FourierHitCover FourierGlobalDefect FourierMeasureTransfer FourierMeasureGates
    FourierNearUnitMain FourierDiagonalInduction
open scoped BigOperators

variable {G Γ : Type*} [AddCommGroup G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup Γ] [Countable Γ]

theorem generic_dense_line_pair_bound {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] (P : C(H, ℝ)) (l : ℝ →+ H) (hd : DenseRange l) (D : ℝ)
    (h : ∀ t x y, |P (l (x + t)) - P (l x) - (P (l (y + t)) - P (l y))| ≤ D) :
    ∀ t x y:H,|P (x+t)-P x-(P (y+t)-P y)|≤D := by
  have aux (F:H→ℝ) (hF:Continuous F) (hh:∀ t,F (l t)≤D) : ∀ x,F x≤D := by
    have hc:IsClosed {x:H|F x≤D}:=isClosed_le hF continuous_const
    have hs:Set.range l⊆{x:H|F x≤D}:=by rintro _ ⟨t,rfl⟩;exact hh t
    have H:=closure_minimal hs hc
    rw [hd.closure_range] at H
    intro x
    exact H (Set.mem_univ x)
  have h1 (t y:ℝ) (x:H): |P (x+l t)-P x-(P (l y+l t)-P (l y))|≤D:=by
    apply aux _ (by fun_prop) _ x
    intro s
    simpa only [map_add] using h t s y
  have h2 (t:ℝ) (x y:H): |P (x+l t)-P x-(P (y+l t)-P y)|≤D:=by
    apply aux _ (by fun_prop) _ y
    intro s
    exact h1 t s x
  intro t x y
  apply aux _ (by fun_prop) _ t
  intro s
  exact h2 s x y

theorem generic_oscillation_of_pair_bound {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [CompactSpace H] (P : C(H, ℝ)) (D : ℝ)
    (h : ∀ t x y:H,|P (x+t)-P x-(P (y+t)-P y)|≤D) :
    ∀ x y,|P x-P y|≤D := by
  obtain ⟨z,_,hz⟩:=isCompact_univ.exists_isMaxOn Set.univ_nonempty P.continuous.continuousOn
  have hzmax (w:H): P w≤P z:=hz (Set.mem_univ w)
  have hle (x y:H): P x-P y≤D:=by
    have hh:=(abs_le.mp (h (x-y) y z)).2
    rw [show y+(x-y)=x by abel_nf] at hh
    linarith [hzmax (z+(x-y))]
  intro x y
  exact abs_le.mpr ⟨by linarith [hle y x],hle x y⟩

variable [IsTopologicalAddGroup G] [PreconnectedSpace G]

/-- Exact compact-character transfer for an actual absolutely summable
character expansion and a real lift modulo a character. -/
theorem compact_phase_oscillation (χf : Γ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χf)
    (hc : ∀ γ, Continuous (χf γ)) (i : Γ →+ ℝ) (hI : Function.Injective i)
    (c : Γ → ℂ) (hs : Summable (fun k => ‖c k‖)) (f : G → ℂ)
    (hF : ∀ g, f g = ∑' k, c k * (AddCircle.toCircle (χf k g) : Circle))
    (M : ℝ) (hM : 1 ≤ M) (hMass : (∑' k, ‖c k‖) ≤ M)
    (hne : ∀ g, |‖f g‖ - 1| ≤ tolerance M)
    (P : C(G, ℝ)) (k0 : Γ)
    (hPhase : ∀ g,
        f g / (‖f g‖ : ℂ) = (Circle.exp (P g) : ℂ) * (AddCircle.toCircle (χf k0 g) : Circle)) :
    ∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  classical
  let l := qLine χf hi hc i
  have hEq (x y:G) (hxy:proj χf x=proj χf y) (k:Γ):χf k x=χf k y :=
      congrFun (congrArg Subtype.val hxy) k
  have hP (x y:G) (hxy:proj χf x=proj χf y):Circle.exp (P x)=Circle.exp (P y):=by
    have he:f x=f y:=by rw [hF x,hF y];congr 1;funext k;rw [hEq x y hxy k]
    have H : (Circle.exp (P x):ℂ)*(AddCircle.toCircle (χf k0 x):ℂ) =
        (Circle.exp (P y):ℂ)*(AddCircle.toCircle (χf k0 x):ℂ) := by
      calc
        _ = f x/(‖f x‖:ℂ):=(hPhase x).symm
        _ = f y/(‖f y‖:ℂ):=by rw [he]
        _ = _ := by rw [hEq x y hxy k0];exact hPhase y
    exact Subtype.ext (mul_right_cancel₀ (Circle.coe_ne_zero _) H)
  obtain ⟨Pq,hPq⟩:=real_lift_descent χf hc P hP
  let F : Γ→ℝ := fun k=>2*Real.pi*i k
  have hFi:Function.Injective F:=by
    intro a b h
    exact hI (mul_left_cancel₀ (by positivity : (2*Real.pi)≠0) h)
  have hchar (t:ℝ) (k:Γ) :
      (AddCircle.toCircle (lineChar i t k):ℂ)=χ t (F k) := by
    rw [←AddCircle.fourier_one]
    unfold lineChar
    simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,AddCircle.fourier_coe_apply]
    unfold χ F
    congr 1
    push_cast
    ring
  let a : ℝ→G := fun t=>(eval_line_realized χf hi hc i t).choose
  have ha : ∀ t k,χf k (a t)=lineChar i t k :=fun t=>(eval_line_realized χf hi hc i t).choose_spec
  have he (t:ℝ):f (a t)=∑' k,c k*χ t (F k):=by
    rw [hF]
    congr 1
    funext k
    rw [ha,hchar]
  have hn (t:ℝ): |‖∑' k,c k*χ t (F k)‖-1|≤tolerance M:=by rw [←he];exact hne _
  obtain ⟨p,hp,harg,hB,hD⟩:=real_frequency_nearunit c F hFi hs M hM hMass hn
  have hproj (t:ℝ):proj χf (a t)=l t:=Subtype.ext (funext (ha t))
  let q : ℝ→ℝ:=fun t=>Pq (l t)+t*F k0
  have hq:Continuous q:=(Pq.continuous.comp (qLine_continuous χf hi hc i)).add
      (continuous_id.mul continuous_const)
  have hphase (t:ℝ):phaseExp (p t)=phaseExp (q t):=by
    rw [harg,←he,hPhase,ha,hchar]
    have hPqt:=hPq (a t)
    rw [hproj] at hPqt
    rw [←hPqt]
    unfold q phaseExp χ
    push_cast
    rw [add_mul,Complex.exp_add]
  have hdiff:=lift_difference_constant p q hp.continuous hq hphase
  have hpair (t x y:ℝ): |Pq (l (x+t))-Pq (l x)-(Pq (l (y+t))-Pq (l y))|≤globalDefect p:=by
    have hh:=(defect_pair_le p hp t x y).trans (defect_le_global p hB t)
    have heq:Pq (l (x+t))-Pq (l x)-(Pq (l (y+t))-Pq (l y))=incr p t x-incr p t y:=by
      have h1:=hdiff (x+t)
      have h2:=hdiff x
      have h3:=hdiff (y+t)
      have h4:=hdiff y
      unfold q at h1 h2 h3 h4
      unfold incr
      linarith
    rw [heq]
    exact hh
  have hpair' := generic_dense_line_pair_bound Pq l (qLine_dense χf hi hc i hI) (globalDefect p)
      hpair
  let : CompactSpace (Q χf):=Q_compact χf hc
  have hosc := generic_oscillation_of_pair_bound Pq (globalDefect p) hpair'
  intro x y
  have H:=hosc (proj χf x) (proj χf y)
  rw [hPq,hPq] at H
  exact (Real.log_le_log (by positivity) (by linarith)).trans hD

universe u
open scoped nonZeroDivisors Cardinal
open Cardinal

/-- Any countable torsion-free additive group embeds additively into the reals.
The proof is algebraic rational localization and dimension comparison. -/
theorem exists_injective_real_hom_universe (G : Type u) [AddCommGroup G] [Countable G]
    [Module.IsTorsionFree ℤ G] :
    ∃ f : G →+ ℝ, Function.Injective f := by
  classical
  let S := (nonZeroDivisors ℤ)
  let V := LocalizedModule S G
  let i := LocalizedModule.mkLinearMap S G
  have hi : Function.Injective i := by
    intro x y h
    change LocalizedModule.mk x (1:S)=LocalizedModule.mk y (1:S) at h
    obtain ⟨r,hr⟩:=LocalizedModule.mk_eq.mp h
    simp only [one_smul] at hr
    exact Module.IsTorsionFree.isSMulRegular (r := (r:ℤ))
        (isRegular_iff_ne_zero.mpr (nonZeroDivisors.ne_zero r.property)) hr
  let : Module ℚ V := LocalizedModule.moduleOfIsLocalization
  have hs : Function.Surjective (fun p : G × S => LocalizedModule.mk p.1 p.2) := by
    intro x
    induction x using LocalizedModule.induction_on with
    | _ g s => exact ⟨(g,s),rfl⟩
  let : Countable V := hs.countable
  have hr : Cardinal.lift.{0} (Module.rank ℚ V) < Cardinal.lift.{u} (Module.rank ℚ ℝ) := by
    rw [Real.rank_rat_real, Cardinal.lift_continuum, Cardinal.lift_id']
    exact (rank_le_card ℚ V).trans_lt
        ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt Cardinal.aleph0_lt_continuum)
  obtain ⟨j,hj⟩ := Module.Free.exists_linearMap_injective_of_lift_rank_lt hr
  exact ⟨j.toAddMonoidHom.comp i.toAddMonoidHom,hj.comp hi⟩

omit [CompactSpace G] [IsTopologicalAddGroup G] in
/-- The abstract group of any faithfully indexed continuous additive
characters of a preconnected domain is itself torsion-free. -/
theorem connected_character_torsion_free {Δ : Type u} [AddCommGroup Δ]
    (χf : Δ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χf)
    (hc : ∀ γ, Continuous (χf γ)) : Module.IsTorsionFree ℤ Δ where
  isSMulRegular := by
    intro n hn a b h
    have hn0 : n≠0:=isRegular_iff_ne_zero.mp hn
    let γ:=a-b
    have hz : n • γ=0:=by
      change n • a=n • b at h
      rw [zsmul_sub,h,sub_self]
    have hz' (g:G) : n • χf γ g=0 := by
      have H:=congrArg (fun k:G→+UnitAddCircle=>k g) (congrArg χf hz)
      simpa using H
    have hsm : IsSMulRegular ℝ n := .of_right_eq_zero_of_smul fun _=>by simp [hn0]
    have hfin : (Set.range (χf γ)).Finite :=
      (AddCircle.finite_torsion_of_isSMulRegular_int (1:ℝ) n hsm).subset (by
        rintro _ ⟨g,rfl⟩;exact hz' g)
    have hs : (Set.range (χf γ)).Subsingleton := by
      by_contra H
      exact hfin.not_infinite
          ((isPreconnected_range (hc γ)).infinite_of_nontrivial (Set.not_subsingleton_iff.mp H))
    have hzero : χf γ=0 := by
      ext g
      have hh := hs (Set.mem_range_self g) (Set.mem_range_self (0:G))
      simpa using hh
    have hγ : γ=0:=hi (hzero.trans (map_zero χf).symm)
    exact sub_eq_zero.mp hγ

/-- Same actual compact phase law, with the frequency embedding supplied
internally by countable torsion-free rational localization. -/
theorem compact_phase_oscillation_native {Δ : Type u} [AddCommGroup Δ] [Countable Δ]
    (χf : Δ →+ (G →+ UnitAddCircle)) (hi : Function.Injective χf)
    (hc : ∀ γ, Continuous (χf γ))
    (c : Δ → ℂ) (hs : Summable (fun k => ‖c k‖)) (f : G → ℂ)
    (hF : ∀ g, f g = ∑' k, c k * (AddCircle.toCircle (χf k g) : Circle))
    (M : ℝ) (hM : 1 ≤ M) (hMass : (∑' k, ‖c k‖) ≤ M)
    (hne : ∀ g, |‖f g‖ - 1| ≤ tolerance M)
    (P : C(G, ℝ)) (k0 : Δ)
    (hPhase : ∀ g,
        f g / (‖f g‖ : ℂ) = (Circle.exp (P g) : ℂ) * (AddCircle.toCircle (χf k0 g) : Circle)) :
    ∀ x y,Real.log (2+|P x-P y|)≤realLineConstant*M^8*(Real.log (2*M))^2 := by
  let : Module.IsTorsionFree ℤ Δ := connected_character_torsion_free χf hi hc
  obtain ⟨i,hI⟩:=exists_injective_real_hom_universe Δ
  exact compact_phase_oscillation χf hi hc i hI c hs f hF M hM hMass hne P k0 hPhase

end FourierCompactPhaseTransfer

end
end FourierBank
