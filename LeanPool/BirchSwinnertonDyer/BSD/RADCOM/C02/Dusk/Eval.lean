/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Sat
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Dusk.Guard
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Virtual.Yard

/-! # Saturation evaluations and guarded splitting -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Dusk

/- First section adapted from RankCircuits.Virtual.Evaluation. -/
open OAI.NumberTheory.RankCircuits Chip Bose Filter Topology MeasureTheory Momentum Spectrum Virtual
open Real (exp)
open scoped RealInnerProductSpace

variable {S : Scene} {p : Nat.Primes} {A : Type}
  [CommRing A] [Algebra (Cp p) A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {u : Store S p A}
namespace Sat
variable (s : Sat u)

section
open scoped Classical in
/-- The `Yard` over `s.R` whose high elements are those `Tapped` after flattening at `x`. -/
def yard (x : S.Site) : Yard (Cp p) s.R where
  High z a := s.Tapped (flat x a) z
  scalar r _ h := s.tapped_const _ r (.of_forall fun _ => h)
  weaken h g := h.flat_le g
  sub h g := h.sub g
  mul h g := h.flat_mul g
  root _ hn h g := h.root hn g

open scoped Classical in
/-- Evaluable at x (finite height tap). -/
def Eval (x : S.Site) (z : s.R) : Prop :=
  ∃ a, s.Tapped (flat x a) z

open scoped Classical in
/-- The separation quotient of the part of the yard at `x`. -/
def D (x : S.Site) : Type 1 := SeparationQuotient (s.yard x).Part

open scoped Classical in
instance (x) : NormedCommRing (s.D x) := by unfold D; infer_instance

open scoped Classical in
instance (x) : NormedAlgebra (Cp p) (s.D x) :=
  SeparationQuotient.instNormedAlgebra (E := (s.yard x).Part) (Cp p)

open SeparationQuotient

open scoped Classical in
/-- The quotient algebra homomorphism from the part of the yard onto `D x`. -/
def point (x) : (s.yard x).Part →ₐ[(Cp p)] s.D x where
  toFun := SeparationQuotient.mk
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl
  commutes' _ := rfl

open scoped Classical in
lemma point_on (x) : Function.Surjective (s.point x) := surjective_mk

open scoped Classical in
lemma norm_point (x q) : ‖s.point x q‖ = ‖q‖ := norm_mk q

open scoped Classical in
lemma norm_unit (x) : ‖(1 : s.D x)‖ ≤ 1 := by
  rw [← map_one (s.point x), s.norm_point]
  exact (s.yard x).unit

open scoped Classical in
lemma ultra (x) (a b : s.D x) : ‖a+b‖ ≤ max ‖a‖ ‖b‖ := by
  obtain ⟨a,rfl⟩ := s.point_on _ a
  obtain ⟨b,rfl⟩ := s.point_on _ b
  rw [← map_add,norm_point,norm_point,norm_point]
  exact (s.yard x).ultra a b

open scoped Classical in
lemma power (x) (a : s.D x) (n : ℕ) (hn : 0 < n) : ‖a^n‖ = ‖a‖^n := by
  obtain ⟨a,rfl⟩ := s.point_on _ a
  rw [← map_pow,norm_point,norm_point]
  exact (s.yard x).power a n hn

open scoped Classical in
instance (x) : IsUltrametricDist (s.D x) := ⟨by
  intro a b c
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  simpa using s.ultra x (a-b) (b-c)⟩

open scoped Classical in
/-- Value, meaningful for evaluable signals. -/
def den (x) (z : s.R) : s.D x :=
  if h : s.Eval x z then s.point x ⟨z,h⟩ else 0

variable {s} {z w : s.R} {x : S.Site} {a : ℝ}

open scoped Classical in
lemma Eval.den (h : s.Eval x z) : s.den x z = s.point x ⟨z,h⟩ := dite_eq_left h

open scoped Classical in
lemma Tapped.eval (h : s.Tapped (flat x a) z) : s.Eval x z := ⟨a,h⟩

open scoped Classical in
lemma Tapped.norm_le (h : s.Tapped (flat x a) z) : ‖s.den x z‖ ≤ exp (-a) := by
  rw [h.eval.den]; exact (norm_point ..).trans_le ((s.yard x).norm_le h)

open scoped Classical in
lemma Eval.tap (h : s.Eval x z) (g : ‖s.den x z‖ < exp (-a)) :
    s.Tapped (flat x a) z := by
  rw [h.den] at g
  exact (s.yard x).of_lt (x:=⟨z,h⟩) ((norm_point ..).symm.trans_lt g)

variable (s)

open scoped Classical in
lemma exists_eval (x) (a : s.D x) : ∃ z, s.Eval x z ∧ s.den x z = a := by
  obtain ⟨⟨z,hz⟩,rfl⟩ := s.point_on _ a
  exact ⟨z,hz,dite_eq_left hz⟩

open scoped Classical in
lemma eval_zero (x) : s.Eval x 0 := ⟨0,s.tapped_zero _⟩

open scoped Classical in
lemma den_zero (x) : s.den x 0 = 0 := by
  rw [(s.eval_zero x).den]; exact map_zero (s.point x)

open scoped Classical in
lemma eval_scalar (x) (r : (Cp p)) : s.Eval x (algebraMap (Cp p) _ r) :=
  (s.yard x).bounded.algebraMap_mem _

open scoped Classical in
lemma den_scalar (x) (r : (Cp p)) : s.den x (algebraMap (Cp p) _ r) = algebraMap (Cp p) _ r := by
  rw [(s.eval_scalar x r).den]; exact (s.point x).commutes r

open scoped Classical in
lemma eval_one (x) : s.Eval x 1 := by simpa using s.eval_scalar x 1

open scoped Classical in
lemma den_one (x) : s.den x 1 = 1 := by simpa using s.den_scalar x 1

variable {s}

open scoped Classical in
lemma Eval.add (hz : s.Eval x z) (hw : s.Eval x w) : s.Eval x (z + w) :=
  (s.yard x).bounded.add_mem hz hw

open scoped Classical in
lemma Eval.den_add (hz : s.Eval x z) (hw : s.Eval x w) :
    s.den x (z + w) = s.den x z + s.den x w := by
  rw [(hz.add hw).den, hz.den, hw.den]; exact map_add (s.point x) ⟨z,hz⟩ ⟨w,hw⟩

open scoped Classical in
lemma Eval.sub (hz : s.Eval x z) (hw : s.Eval x w) : s.Eval x (z - w) :=
  (s.yard x).bounded.sub_mem hz hw

open scoped Classical in
lemma Eval.den_sub (hz : s.Eval x z) (hw : s.Eval x w) :
    s.den x (z - w) = s.den x z - s.den x w := by
  rw [(hz.sub hw).den, hz.den, hw.den]; exact map_sub (s.point x) ⟨z,hz⟩ ⟨w,hw⟩

open scoped Classical in
lemma Eval.mul (hz : s.Eval x z) (hw : s.Eval x w) : s.Eval x (z * w) :=
  (s.yard x).bounded.mul_mem hz hw

open scoped Classical in
lemma Eval.den_mul (hz : s.Eval x z) (hw : s.Eval x w) :
    s.den x (z * w) = s.den x z * s.den x w := by
  rw [(hz.mul hw).den, hz.den, hw.den]; exact map_mul (s.point x) ⟨z,hz⟩ ⟨w,hw⟩

open scoped Classical in
lemma Eval.neg (hz : s.Eval x z) : s.Eval x (-z) :=
  (s.yard x).bounded.neg_mem hz

open scoped Classical in
lemma Eval.den_neg (hz : s.Eval x z) : s.den x (-z) = -s.den x z := by
  rw [hz.neg.den, hz.den]; exact map_neg (s.point x) ⟨z,hz⟩

open scoped Classical in
lemma Eval.smul (hz : s.Eval x z) (r : (Cp p)) : s.Eval x (r • z) :=
  (s.yard x).bounded.smul_mem hz r

open scoped Classical in
lemma Eval.den_smul (hz : s.Eval x z) (r : (Cp p)) : s.den x (r • z) = r • s.den x z := by
  rw [(hz.smul r).den,hz.den]; exact map_smul (s.point x) r ⟨z,hz⟩

open scoped Classical in
lemma Eval.zero_iff (hz : s.Eval x z) :
    s.den x z = 0 ↔ ∀ h, s.Tapped (flat x h) z :=
  ⟨fun he _ => hz.tap (by rw [he,norm_zero]; positivity), fun g =>
    norm_le_zero_iff.mp (exp_test le_rfl fun a _ => (g a).norm_le)⟩

end

open scoped Classical in
/-- Steep tap for this fence, anchored at o. -/
def Steep (c : E → S.Site) (o : E) (f : Fence E) (x : s.R) :=
  ∃ h, s.Tapped ((f.atLine o h).map c) x

open scoped Classical in
/-- The element `x` is steep at `o` for every fence in `t`. -/
def Keeps (c : E → S.Site) (o : E) (t : Gates E) (x : s.R) :=
  ∀ f ∈ t, s.Steep c o f x

open scoped Classical in
/-- For every fence in `t` the element `x` is steep at some point. -/
def Guards (c : E → S.Site) (t : Gates E) (x : s.R) :=
  ∀ f ∈ t, ∃ o, s.Steep c o f x

open scoped Classical in
/-- Predicate attainable by preserving finitely many taps. -/
def Captures (c : E → S.Site) (x : s.R) (P : s.R → Prop) :=
  ∃ L : Finset (Line E), (∀ l ∈ L, s.Tapped (l.map c) x) ∧
    ∀ y : s.R, (∀ l ∈ L, s.Tapped (l.map c) y) → P y

variable {s} {c : E → S.Site} {o : E} {t : Gates E} {x y : s.R} {P Q : s.R → Prop}

section
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Classical in
lemma Captures.imp (h : s.Captures c x P) (g : ∀ y, P y → Q y) : s.Captures c x Q :=
  let ⟨_,a,b⟩ := h; ⟨_,a, fun y hy => g y (b y hy)⟩

open scoped Classical in
lemma Captures.and (h : s.Captures c x P) (k : s.Captures c x Q) :
    s.Captures c x (fun y => P y ∧ Q y) := by
  obtain ⟨L,a,b⟩ := h
  obtain ⟨K,d,e⟩ := k
  refine ⟨L ∪ K, ?_, ?_⟩
  · exact fun l hl => (Finset.mem_union.mp hl).elim (a l) (d l)
  · exact fun y hy => ⟨b y (fun l hl => hy l (Finset.mem_union_left _ hl)),
      e y (fun l hl => hy l (Finset.mem_union_right _ hl))⟩

open scoped Classical in
lemma captures_all {ι : Type*} (L : Finset ι) {P : ι → s.R → Prop}
    (h : ∀ i ∈ L, s.Captures c x (P i)) :
    s.Captures c x (fun y => ∀ i ∈ L, P i y) := by
  induction L using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert _ _ _ ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at h ⊢
    exact h.1.and (ih h.2)

open scoped Classical in
lemma tap_capture (l : Line E) (h : s.Tapped (l.map c) x) :
    s.Captures c x (s.Tapped (l.map c)) :=
  ⟨{l}, by simpa, by simp⟩

open scoped Classical in
lemma Tapped.capture {a} (h : s.Tapped (flat (c o) a) x) :
    s.Captures c x (s.Tapped (flat (c o) a)) :=
  tap_capture (flat o a) h

open scoped Classical in
lemma Eval.capture (h : s.Eval (c o) x) :
    s.Captures c x (s.Eval (c o)) := by
  obtain ⟨_, h⟩ := h; exact h.capture.imp fun _ hy => hy.eval

end

open scoped Classical in
lemma Steep.capture {f} (h : s.Steep c o f x) : s.Captures c x (s.Steep c o f) :=
  let ⟨_,h⟩ := h; (tap_capture _ h).imp fun _ hy => ⟨_,hy⟩

open scoped Classical in
lemma Keeps.capture (h : s.Keeps c o t x) : s.Captures c x (s.Keeps c o t) :=
  captures_all t fun f hf => (h f hf).capture

open scoped Classical in
lemma Guards.capture (h : s.Guards c t x) : s.Captures c x (s.Guards c t) :=
  captures_all (P:=fun f y => ∃ o, s.Steep c o f y) t fun f hf =>
    let ⟨_,h⟩ := h f hf; h.capture.imp fun _ hy => ⟨_,hy⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped Classical in
private lemma split_nneg (hc : IsChart c) (f : Fence E) (hf : 0 ≤ f.b)
    (hx : s.Eval (c o) x) (h : s.Captures c x P) :
    ∃ y z, x = y + z ∧ P y ∧ P z ∧ s.Steep c o f y ∧ s.Steep c o f.flip z := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨L,fr,cap⟩ := h
  let b := flat o a
  let L' := insert b L
  let lo := f.atLine o (a-2)
  let hi := f.flip.atLine o (a-2)
  have hlo (n) : (lo n).score + 2 ≤ (b n).score := by
    change a-2 - n*f.b + 2 ≤ a
    linarith [show 0 ≤ (n:ℝ)*f.b by positivity]
  have hmin (n q) : min ((lo n).profile q) ((hi n).profile q) ≤ (b n).profile q := by
    unfold lo hi
    rw [Fence.at_profile,Fence.at_profile,Fence.flip_u,Fence.flip_b,inner_neg_left]
    change min _ _ ≤ a + ⟪o,q⟫
    cash
  obtain ⟨t,low,cov,h⟩ := free_tool hc L' lo hi (Finset.mem_insert_self ..) hlo hmin
  have hf' : ∀ᶠ i in s.lim, Free (mask p t (s.get i x)) (s.v i).r :=
    (hx.and ((eventually_all_finset L).mpr fr)).mono fun i hh =>
      h _ _ (by simp only [L', Finset.mem_insert, forall_eq_or_imp]; exact hh)
  obtain ⟨z,hz⟩ := s.solve hf'
  have kept (l) (hl : l ∈ insert hi L') : s.Tapped (l.map c) z :=
    hz.mono fun i hz => hz.weaken ((tap_bank t.upper _ (.of_forall (cov l hl))).trans
      (le_add_of_nonneg_right (token_nn _)))
  have kz (l) (hl : l ∈ L) : s.Tapped (l.map c) z :=
    kept l (by simp [L',hl])
  refine ⟨x-z, z, (sub_add_cancel x z).symm, cap _ (fun l hl => (fr l hl).sub (kz l hl)),
    cap _ kz, ⟨a-2,?_⟩, ⟨_,kept hi (by simp)⟩⟩
  change s.Tapped (lo.map c) _
  rw [← low]
  exact hz.mono fun i hz => hz.weaken (le_add_of_nonneg_left (token_nn _))

open scoped Classical in
/-- Exact splitting with steep taps, preserving any finite collection
of taps (incl other fences, or taps witnessing evaluability elsewhere). -/
lemma Captures.split (hc : IsChart c) (f : Fence E)
    (hx : s.Eval (c o) x) (h : s.Captures c x P) :
    ∃ y z, x = y + z ∧ P y ∧ P z ∧ s.Steep c o f y ∧ s.Steep c o f.flip z := by
  rcases le_total 0 f.b with hf|hf
  · exact split_nneg hc f hf hx h
  obtain ⟨y,z,e,a,b,d,g⟩ := split_nneg hc f.flip (neg_nonneg.mpr hf) hx h
  exact ⟨z,y,e.trans (add_comm ..),b,a,by simpa using g,d⟩

open scoped Classical in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Keeps.guards (h : s.Keeps c o t x) : s.Guards c t x :=
  fun f hf => ⟨_,h f hf⟩

open scoped Classical in
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Guards.sample (h : s.Guards c t x) :
    ∀ᶠ i in s.lim, Guard c (s.v i).r t (s.get i x) :=
  (eventually_all_finset t).mpr fun f hf =>
    let ⟨_,_,h⟩ := h f hf; h.mono fun _ hi => ⟨_,_,hi⟩

namespace Guards
variable {U : Set E} {z : E} {a b : ℝ}

open scoped Classical in
lemma move (h : s.Guards c t x) (hc : IsChart c) (plan : Plan U t)
    (src : s.Tapped (flat (c o) a) x)
    (old : s.Eval (c z) x)
    (dom : ∀ q ∈ U, b + ⟪z - o, q⟫ ≤ a) :
    ‖s.den (c z) x‖ ≤ exp (-b) := by
  refine exp_test (Real.exp_pos _).le fun b' hb => Tapped.norm_le ?_
  rw [Real.exp_lt_exp, neg_lt_neg_iff] at hb
  obtain ⟨k,hk⟩ := old
  exact ((h.sample.and src).and hk).mono fun i g =>
    g.1.1.move hc plan g.1.2 ⟨k,g.2⟩ (fun q hq => by linarith [dom q hq])
      (fun h0 => hb.trans_le (by simpa using dom 0 h0))

open scoped Classical in
lemma zero (h : s.Guards c t x) (hc : IsChart c) (plan : Plan ∅ t)
    (hx : s.Eval (c z) x) : s.den (c z) x = 0 :=
  let ⟨_,src⟩ := hx
  norm_le_zero_iff.mp (exp_test le_rfl fun b _ => h.move hc plan src hx (by simp))

open scoped Classical in
lemma transport (h : s.Guards c t x) (hc : IsChart c) (plan : Plan U t)
    (ho : s.Eval (c o) x) (hz : s.Eval (c z) x)
    {d : ℝ} (dom : ∀ q ∈ U, ⟪z - o, q⟫ ≤ d) :
    ‖s.den (c z) x‖ ≤ exp d * ‖s.den (c o) x‖ := by
  rw [← div_le_iff₀' (Real.exp_pos _)]
  refine exp_test (norm_nonneg _) fun a ha => ?_
  rw [div_le_iff₀' (Real.exp_pos _), ← Real.exp_add, show d + -a = -(a-d) by ring]
  exact h.move hc plan (ho.tap ha) hz (fun q hq => by linarith [dom q hq])

end Guards

open scoped Classical in
lemma Eval.blend {z : E} (hc : IsChart c)
    (ho : s.Eval (c o) x) (hz : s.Eval (c z) x)
    {v : ℝ} (hv : v ∈ Set.Icc 0 1) :
    s.Eval (c ((1-v) • o + v • z)) x := by
  obtain ⟨_,ho⟩ := ho
  obtain ⟨_,hz⟩ := hz
  exact ⟨_,(ho.and hz).mono fun _ h => tap_flat_blend hc h.1 h.2 hv
    (sub_lt_self _ zero_lt_one)⟩

open scoped Classical in
lemma Eval.steep {f : Fence E} (hc : IsChart c)
    (ho : s.Eval (c o) x) (hf : s.Steep c o f x)
    {v : ℝ} (hv : 0 ≤ v) :
    s.Eval (c (o + v • f.u)) x := by
  obtain ⟨_,ho⟩ := ho
  obtain ⟨_,hf⟩ := hf
  exact ⟨_,(ho.and hf).mono fun _ h => tap_steep_blend hc f h.1 h.2 hv
    (sub_lt_self _ zero_lt_one)⟩

end Sat
end OAI.NumberTheory.BSD.RADCOM.Dusk
