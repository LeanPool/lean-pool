/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Walk0
public import LeanPool.SunFourSquareCubic.A273568Walk1
public import LeanPool.SunFourSquareCubic.A273568Walk2
public import LeanPool.SunFourSquareCubic.A273568Walk3
public import LeanPool.SunFourSquareCubic.A273568Walk4
public import LeanPool.SunFourSquareCubic.A273568Walk5
public import LeanPool.SunFourSquareCubic.A273568Walk6
public import LeanPool.SunFourSquareCubic.A273568Walk7
public import LeanPool.SunFourSquareCubic.A273568Walk8
public import LeanPool.SunFourSquareCubic.A273568Walk9
public import LeanPool.SunFourSquareCubic.A273568WalkDefs
public import LeanPool.SunFourSquareCubic.A273568GeoAlgebra
public import LeanPool.SunFourSquareCubic.A273568Verified

/-! # Walk Proof -/

@[expose] public section

namespace Sun273568.Walk

lemma act_mul (A B : Mat) (v : Vec) : act (compose A B) v = act A (act B v) := by
  simp only [compose,act,right_dot]

lemma act_scale (A : Mat) (d : ℤ) (v : Vec) : act A (scale d v) = scale d (act A v) := by
  simp only [act,scale_dot]
  rfl

lemma smul (a b : ℤ) (v : Vec) : scale a (scale b v) = scale (a * b) v := by
  simp only [scale,mul_assoc]

/-- The carries condition used in the walk proof argument. -/
def Carries (p : ℕ) (R : ℕ → Vec → Prop) (e : Arc) : Prop :=
  ∀ v, R e.src v → ∃ w, R e.dst w ∧ act e.mat v = scale p w

/-- The seen condition used in the walk proof argument. -/
def Seen (R : ℕ → Vec → Prop) (l : List Arc) : Prop :=
  ∃ e ∈ l, ∃ v, R e.src v

lemma bring_in (p : ℕ) (R : ℕ → Vec → Prop) (l r : List Arc)
    (f : feeds l r = true) (h : ∀ e ∈ r, Carries p R e)
    (s : Seen R (r ++ l)) : Seen R l := by
  induction r with
  | nil => simpa using s
  | cons a r ih =>
    rw [feeds,Bool.and_eq_true,List.any_eq_true] at f
    apply ih f.2 (fun e he => h e (List.mem_cons_of_mem a he))
    obtain ⟨e,he,v,hv⟩ := s
    rw [List.cons_append,List.mem_cons] at he
    rcases he with rfl|he
    · obtain ⟨b,hb,eq⟩ := f.1
      obtain ⟨w,hw,_⟩ := h e (by simp) v hv
      exact ⟨b,hb,w,by rwa [beq_iff_eq.mp eq]⟩
    · exact ⟨e,he,v,hv⟩

lemma traverse (p : ℕ) (R : ℕ → Vec → Prop) (l : List Arc) (i j : ℕ)
    (f : chain i l j = true) (h : ∀ e ∈ l, Carries p R e)
    (v : Vec) (hv : R i v) :
    ∃ w, R j w ∧ act (product l) v = scale ((p : ℤ) ^ l.length) w := by
  induction l generalizing i v with
  | nil =>
    rw [chain,beq_iff_eq] at f
    subst j
    exact ⟨v,hv,by simp [product,act,dot,scale]⟩
  | cons a l ih =>
    rw [chain,Bool.and_eq_true,beq_iff_eq] at f
    obtain ⟨u,hu,eu⟩ := h a (by simp) v (f.1 ▸ hv)
    obtain ⟨w,hw,ew⟩ := ih _ f.2 (fun e he => h e (List.mem_cons_of_mem _ he)) u hu
    exact ⟨w,hw,by rw [product,act_mul,eu,act_scale,ew,smul,List.length_cons,pow_succ']⟩

lemma finish (p : ℕ) (R : ℕ → Vec → Prop) (l : List Arc) (i j : ℕ)
    (f : chain i l j = true) (h : ∀ e ∈ l, Carries p R e)
    (s : Seen R l) : ∃ w, R j w := by
  induction l generalizing i with
  | nil => obtain ⟨e,he,_⟩ := s; simp at he
  | cons a l ih =>
    obtain ⟨e,he,v,hv⟩ := s
    rw [List.mem_cons] at he
    rcases he with rfl|he
    · have eq : (i == e.src) = true := by
        have ff := f
        rw [chain,Bool.and_eq_true] at ff
        exact ff.1
      obtain ⟨w,hw,_⟩ := traverse p R (e::l) i j f h v (by rwa [beq_iff_eq.mp eq])
      exact ⟨w,hw⟩
    · rw [chain,Bool.and_eq_true] at f
      exact ih _ f.2 (fun b hb => h b (List.mem_cons_of_mem _ hb)) ⟨e,he,v,hv⟩

lemma finite_norm (N : ℕ) (R : Vec → Prop) (h : ∀ v, R v → dot v v = (N : ℤ)) :
    Set.Finite {v | R v} := by
  let B := Set.Icc (-(N : ℤ)) (N : ℤ)
  have hb : B.Finite := Set.finite_Icc _ _
  apply (hb.prod (hb.prod hb)).subset
  intro v hv
  have e := h v hv
  unfold dot at e
  have sq (x : ℤ) : x ≤ x * x ∧ -x ≤ x * x := by
    rcases le_or_gt 1 x with hx|hx
    · constructor <;> nlinarith
    · have : x ≤ 0 := by omega
      by_cases h0 : x = 0
      · simp [h0]
      have : x ≤ -1 := by omega
      constructor <;> nlinarith
  have bound (x : ℤ) (hx : x * x ≤ (N : ℤ)) : x ∈ B := by
    have hh := sq x
    exact ⟨by omega,by omega⟩
  exact ⟨bound _ (by nlinarith [sq_nonneg v.2.1,sq_nonneg v.2.2]),
    bound _ (by nlinarith [sq_nonneg v.1,sq_nonneg v.2.2]),
    bound _ (by nlinarith [sq_nonneg v.1,sq_nonneg v.2.1])⟩

end Sun273568.Walk

namespace Sun273568.Walk

/-- The catalog data for the walk proof construction. -/
def catalog := family0 ++ family1 ++ family2 ++ family3 ++ family4 ++ family5 ++ family6 ++
  family7 ++ family8 ++ family9

theorem checked_all : catalog.all test = true := by
  simp only
    [catalog, List.all_append, tested0, tested1, tested2, tested3, tested4,
      tested5, tested6, tested7, tested8, tested9, Bool.and_true]

/-- The valid data for the walk proof construction. -/
def Valid (N : ℕ) (v : Vec) :=
  dot v v = (N : ℤ) ∧ Primitive v.1 v.2.1 v.2.2

/-- The geometric argument only needs to realize one listed source and
    provide a local integral move at each realized source of that component. -/
def Enter (N : ℕ) (g : Component) : Prop :=
  g.p.Prime ∧ ¬(g.p : ℤ) ∣ (N : ℤ) ∧ ∃ R : ℕ → Vec → Prop,
    Seen (fun i v => R i v ∧ Valid N v) (g.incoming ++ g.loop) ∧
    ∀ e ∈ g.incoming ++ g.loop, ∀ v, R e.src v → Valid N v →
      ∃ w, R e.dst w ∧ act e.mat v = scale g.p w

theorem trap (N : ℕ) (g : Component) (hg : g ∈ catalog) (entry : Enter N g) : Trapped N := by
  classical
  obtain ⟨hp,hN,R,hstart,move⟩ := entry
  have good := List.all_eq_true.mp checked_all g hg
  unfold test at good
  split at good
  · contradiction
  next c hc =>
    simp only [Bool.and_eq_true,beq_iff_eq] at good
    obtain ⟨⟨⟨⟨link,feed⟩,orth⟩,W⟩,D⟩ := good
    let T (i : ℕ) (v : Vec) := R i v ∧ Valid N v
    have hall (e : Arc) (he : e ∈ g.incoming ++ g.loop) : Carries g.p T e := by
      intro v hv
      obtain ⟨w,hw,eq⟩ := move e he v hv.1 hv.2
      have ho := Geo.orth_ok (List.all_eq_true.mp orth e he)
      have hn : (g.p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact ⟨w,⟨hw,(RotationStep.norm hn ho eq).trans hv.2.1,
        RotationStep.primitive hp ho eq (by rw [hv.2.1]; exact hN) hv.2.2⟩,eq⟩
    have core (e : Arc) (he : e ∈ g.loop) := hall e (List.mem_append_right _ he)
    have hs := bring_in g.p T g.loop g.incoming feed
      (fun e he => hall e (List.mem_append_left _ he)) hstart
    obtain ⟨v0,h0⟩ := finish g.p T g.loop g.base g.base link core hs
    have fin := finite_norm N (T g.base) (fun _ h => h.2.1)
    have mem : c ∈ cycles := List.mem_of_getElem? hc
    refine ⟨c,mem,fin.toFinset,⟨v0,fin.mem_toFinset.mpr h0⟩,?_⟩
    intro v hv
    have h : T g.base v := fin.mem_toFinset.mp hv
    obtain ⟨u,hu,eu⟩ := traverse g.p T g.loop g.base g.base link core v h
    obtain ⟨w,hw,ew⟩ := traverse g.p T g.loop g.base g.base link core u hu
    refine ⟨h.2.1,h.2.2,w,fin.mem_toFinset.mpr hw,?_⟩
    rw [← W,← D,act_mul,eu,act_scale,ew,smul,sq]

theorem bound (N : ℕ) (h : ∃ g ∈ catalog, Enter N g) : N ≤ 131205 := by
  obtain ⟨g,hg,e⟩ := h
  exact trapped_bound N (trap N g hg e)

end Sun273568.Walk
