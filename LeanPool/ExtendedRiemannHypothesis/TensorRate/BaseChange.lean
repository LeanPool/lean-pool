/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Singleton
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.PriceImage
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Normalization
public import LeanPool.ExtendedRiemannHypothesis.TensorRate.PriceLaws

/-!
# From finite prices to all placements

In particular, for ordinary prices, we can work directly in the
TensorPrice API by first extending the field beyond number fields.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice

variable {K F S T : Type} [Field K] [Field F]

open scoped Classical in
/-- A lift through a field extension. -/
def PriceLift (σ : K →+* F) (p : Obj K S → ℝ) (q : Price F S) : Prop :=
  ∀ x, q (Obj.base σ x) = p x

open scoped Classical in
lemma PriceLift.d {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S} (h : PriceLift σ p q)
    (a b : S) :
    q.d a b = p (Raw.edge K a b (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_edge]; rfl

open scoped Classical in
lemma PriceLift.width {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S} (h : PriceLift σ p q)
    {I : Type} [Finite I] (f : I → S) :
    q.width f = p (Raw.label K f (Fin 2)).obj := by
  rw [← h,← Raw.base_obj,Raw.base_label]; rfl

open scoped Classical in
/-- Finite to global (adapted from `TensorPrice.extend_field`). -/
lemma lift_global (σ : K →+* F) (p : Obj K S → ℝ)
    (h : ∀ s : Finset S, ∃ q,
      PriceLift σ (fun x => p (Obj.map (Subtype.val : s → S) x)) q) :
    ∃ q, PriceLift σ p q := by
  let C (s : Finset S) : Set (Price F S) :=
    {q | ∀ x, x.supp ⊆ (s : Set S) → q (Obj.base σ x) = p x}
  have closed (s) : IsClosed (C s) := by
    simp only [C,Set.ofPred_forall]
    exact isClosed_iInter (fun _ => isClosed_iInter (fun _ =>
      isClosed_eq (Price.continuous_eval _) continuous_const))
  have mono : Antitone C := fun _ _ g _ hq x hx => hq x (hx.trans g)
  let D (a b : S) := p (Raw.edge K a b (Fin 2)).obj
  have step (s : Finset S) (f : S → s)
      (e : Set.EqOn (Subtype.val ∘ f) id s) :
      ∃ q ∈ C s, ∀ a ∈ s, ∀ b ∈ s, q.d a b = D a b := by
    obtain ⟨v,hv⟩ := h s
    refine ⟨v.pull f, ?_, fun a ha b hb => ?_⟩
    · intro x hx
      rw [Price.pull_apply, Obj.map_base, hv]
      dsimp only
      rw [Obj.map_map,
        Obj.map_congr (e.mono hx), Obj.map_id]
    · rw [Price.d_pull, hv.d,← Raw.map_obj,Raw.map_edge]
      exact congrArg₂ D (e ha) (e hb)
  cases isEmpty_or_nonempty S
  · obtain ⟨q,hq,_⟩ := step ∅ isEmptyElim (fun x => isEmptyElim x)
    exact ⟨q,fun x => hq x (fun {a} => isEmptyElim a)⟩
  obtain ⟨q,_,hq⟩ := glue D C closed mono (by
    intro s _
    exact step s (fun a => if ha : a ∈ s then ⟨a,ha⟩ else Classical.ofNonempty)
      (fun _ ha => by simp [Finset.mem_coe.mp ha]))
  exact ⟨q,fun x => hq x.finite_supp.toFinset x (by simp)⟩

open scoped Classical in
lemma lift_zero (σ : K →+* F) (p : Obj K S → ℝ) (h : ∀ x, p x = 0) :
    ∃ q, PriceLift σ p q := ⟨0, fun x => (h x).symm⟩

open scoped Classical in
lemma lift_scaled (σ : K →+* F)
    (φ : Point K S) (a : ℝ) (ha : 0 ≤ a) {p : Obj K S → ℝ}
    (hp : ∀ x, p x = a * Real.logb 2 (φ x))
    (q : Price F S) (hq : ∀ x, q.ρ (Obj.base σ x) = φ x) :
    ∃ r, PriceLift σ p r := by
  refine ⟨q.scale a ha,fun x => ?_⟩
  rw [Price.scale_apply,hp,← hq,Full.log]

open scoped Classical in
lemma price_id {p : Obj K S → ℝ} (h : ∃ q, PriceLift (RingHom.id K) p q) : IsPrice p := by
  obtain ⟨q,hq⟩ := h
  rw [show p = (q : Obj K S → ℝ) by funext; rw [← hq,base_id]]
  exact q.spec

open scoped Classical in
lemma scaled_lone [Subsingleton S] (p : Obj K S → ℝ) :
    Scaled p ↔ ∀ x, p x = 0 := by
  refine ⟨?_,Or.inl⟩
  rintro (g|⟨φ,a,_,g⟩) x
  · exact g x
  rw [g]
  by_cases z : x = 0
  · simp [z,φ.property.zero]
  rw [show φ x = φ 1 from le_antisymm (φ.res (res_lone one_ne_zero x)) (φ.res (res_lone z 1)),
    φ.property.one,Real.logb_one,mul_zero]

open scoped Classical in
lemma Scaled.base (σ : K →+* F) {p : Obj F S → ℝ} (h : Scaled p) :
    Scaled (fun x => p (Obj.base σ x)) := by
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact Or.inl (fun _ => g _)
  exact Or.inr ⟨φ.base σ,a,ha,fun _ => g _⟩

open scoped Classical in
lemma Scaled.lift [Finite S] (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : Scaled p) :
    ∃ q, PriceLift σ p q := by
  cases isEmpty_or_nonempty S
  · exact lift_zero σ p ((scaled_lone p).mp h)
  rcases h with g | ⟨φ,a,ha,g⟩
  · exact lift_zero σ p g
  obtain ⟨q,_,hq⟩ := Full.priced_nf σ nf φ
  exact lift_scaled σ φ a ha.le g q hq

open scoped Classical in
lemma IsRates.lift (σ : K →+* F) (nf : ¬ NumberField F)
    {p : Obj K S → ℝ} (h : IsRates p) :
    ∃ q, PriceLift σ p q :=
  lift_global σ p (fun s => (h s).lift σ nf)

open scoped Classical in
lemma Rates.big (p : Rates K S) :
    ∃ (E : Type) (_ : Field E) (σ : K →+* E) (_ : ¬ NumberField E)
      (_ : Infinite E) (q : Price E S),
      PriceLift σ (p : Obj K S → ℝ) q := by
  obtain ⟨E,_,σ,nf,ie⟩ := exists_big K
  exact ⟨E,_,σ,nf,ie,p.property.lift σ nf⟩

open scoped Classical in
lemma IsRates.base (σ : K →+* F) {p : Obj F S → ℝ} (h : IsRates p) :
    IsRates (fun x => p (Obj.base σ x)) := by
  intro s
  simp_rw [← Obj.map_base]
  exact (h s).base σ

open scoped Classical in
lemma PriceLift.rates {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S}
    (h : PriceLift σ p q) : IsRates p := by
  rw [← funext h]
  exact (Full.rates q).base σ

open scoped Classical in
lemma PriceLift.pull {σ : K →+* F} {p : Obj K S → ℝ} {q : Price F S}
    (h : PriceLift σ p q) (f : T → S) :
    PriceLift σ (fun x => p (Obj.map f x)) (q.pull f) := by
  intro x; rw [Price.pull_apply,Obj.map_base,h]

open scoped Classical in
lemma Rates.is_pull (p : Rates K S) (f : T → S) :
    IsRates (fun x => p (Obj.map f x)) := by
  obtain ⟨_,_,_,_,_,_,g⟩ := p.big
  exact (g.pull f).rates

open scoped Classical in
lemma finite_rates [Finite S] (p : Obj K S → ℝ) :
    Scaled p ↔ IsRates p := by
  obtain ⟨E,_,σ,nf,_⟩ := exists_big K
  constructor
  · intro h
    obtain ⟨_,hq⟩ := h.lift σ nf
    exact hq.rates
  · intro h
    obtain ⟨q,hq⟩ := h.lift σ nf
    rw [← funext hq]
    exact (Full.scaled q).base σ

open scoped Classical in
theorem priceCorrespondence : PriceCorrespondence where
  rates := Full.rates
  price h p := price_id (p.property.lift _ h)
  lift σ h p := p.property.lift σ h
  base σ p := p.property.base σ
  pull := Rates.is_pull
  direct p L t g := Full.direct p L t g

open scoped Classical in
instance : T2Space (Rates K S) := inferInstanceAs (T2Space {p : Obj K S → ℝ // IsRates p})

variable [Finite S]

open scoped Classical in
lemma Point.atWidth_rates (φ : Point K S) {w : ℝ} (hw : 0 ≤ w) :
    IsRates (φ.atWidth w) := by
  apply (finite_rates _).mp
  rcases hw.eq_or_lt with rfl|hw
  · exact Or.inl (fun _ => zero_mul _)
  exact Or.inr ⟨φ,w,hw,fun _ => rfl⟩

open scoped Classical in
lemma Rates.collapsed (p : Rates K S) (h : p.width id ≤ 0) (x) : p x = 0 := by
  obtain ⟨_,_,_,_,_,q,g⟩ := p.big
  have le : q.width id ≤ 0 := (g.width id).le.trans h
  rw [← g]
  exact Full.collapsed q (le_antisymm le (q.width_nonneg id)) _

variable [Nonempty S]

open scoped Classical in
lemma Point.bit_width (φ : Point K S) (w : ℝ) : φ.atWidth w (coin K S) = w := by
  rw [atWidth,φ.bit]; norm_num

open scoped Classical in
open Topology in
lemma width_homeo {w : ℝ} (hw : 0 < w) :
    ∃ e : Point K S ≃ₜ {p : Rates K S // p.width id = w},
      ∀ φ x, (e φ).val x = φ.atWidth w x := by
  let f (φ : Point K S) : {p : Rates K S // p.width id = w} :=
    ⟨⟨_,φ.atWidth_rates hw.le⟩,φ.bit_width w⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply continuous_pi
    intro x
    by_cases z : x = 0
    · have hzero (φ : Point K S) : φ.atWidth w 0 = 0 := by
        rw [Point.atWidth, φ.property.zero, Real.logb_zero, mul_zero]
      simpa only [z, hzero] using (continuous_const : Continuous fun _ : Point K S => (0 : ℝ))
    exact continuous_const.mul (((Point.continuous_eval x).log
      (fun φ => (φ.pos z).ne')).div_const _)
  have hf : Function.Bijective f := by
    constructor
    · intro φ ψ e
      apply Subtype.ext
      funext x
      by_cases z : x = 0
      · rw [z,φ.property.zero,ψ.property.zero]
      have h : φ.atWidth w x = ψ.atWidth w x :=
        congrArg (fun p => p.val x) e
      have logeq := (div_left_inj₀ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne').mp
        (mul_left_cancel₀ hw.ne' h)
      exact Real.log_injOn_pos (φ.pos z) (ψ.pos z) logeq
    · rintro ⟨p,hp⟩
      change p (coin K S) = w at hp
      rcases (finite_rates _).mpr p.prop with h|⟨φ,a,_,g⟩
      · exact (hw.ne' (hp.symm.trans (h _))).elim
      · have ea : w = a := hp.symm.trans ((g _).trans (φ.bit_width a))
        refine ⟨φ,Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
        change φ.atWidth w x = p x
        rw [ea]; exact (g x).symm
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) cf,fun _ _ => rfl⟩

open scoped Classical in
theorem widthScale : WidthScale where
  of_point φ _ hw := ⟨φ.atWidth_rates hw,φ.bit_width _⟩
  collapsed := Rates.collapsed
  homeo _ _ _ _ _ _ hw := width_homeo hw
  rho {K S} _ _ _ p := by
    refine ⟨fun h => ?_, Full.isPoint p⟩
    change p (coin K S) = 1
    have b : p.ρ (coin K S) = 2 := Point.bit ⟨_,h⟩
    rw [← Full.log,b]; norm_num
  ordinary h φ := by simpa only [base_id] using Full.priced_nf (RingHom.id _) h φ
  notNF K _ := not_nf_real_card _ (algebraMap ℝ K).injective

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
