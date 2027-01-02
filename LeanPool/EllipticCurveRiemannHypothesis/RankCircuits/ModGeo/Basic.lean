/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Modular.Preserves
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Modular.Calculus
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.PriceGeometry.Interface
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.PriceGeometry.Assembly

/-! # Modular prices and pullbacks -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

open OAI.NumberTheory.Transcendence.Tensor.WireGeometry

variable {S T U X : Type}

section
variable {w : Finset S → ℝ} {p : Price w (trivAV ℚ)}

open scoped Classical in
lemma Preserves.respects [Finite S] (h : Preserves p) : Respects p := by
  intro X Y _ _ L t M u hc
  simpa only [Layout.map_id] using h id hc

open scoped Classical in
lemma Respects.preserves [Finite S] (h : Respects p) : Preserves p :=
  fun f _ _ _ _ _ _ _ _ hc => h (hc.map f)

open scoped Classical in
lemma Preserves.pull (h : Preserves p) (f : T → S) : Preserves (p.pull f) := by
  intro I _ g X Y _ _ L t M u hc
  simpa only [Price.pull_val, Layout.map_comp] using h (f ∘ g) hc

open scoped Classical in
lemma Preserves.scale_triv (h : Preserves p) {r : ℝ} (hr : 0 < r) :
    Preserves (p.scaleTriv hr) :=
  fun f _ _ _ _ _ _ _ _ hc => scaleBot_mono hr.le (h f hc)

end

open scoped Classical in
/-- Modular-price bundle. -/
structure MPrice (S : Type) where
  /-- The real-valued function on finite subsets of `S` giving the weights. -/
  W : Finset S → ℝ
  /-- The price for the weights `W` relative to the trivial abelian variety over `ℚ`. -/
  price : Price W (trivAV ℚ)
  preserves : Preserves price

namespace MPrice

variable (p : MPrice S)

open scoped Classical in
lemma respects [Finite S] : Respects p.price := Preserves.respects p.preserves

open scoped Classical in
/-- Site pseudodistance (pair width). -/
def d : Distance S := p.price.d

open scoped Classical in
lemma d_nonneg (a b : S) : 0 ≤ p.d a b := p.price.d_nonneg ..

open scoped Classical in
@[simp] lemma d_self (a : S) : p.d a a = 0 := p.price.d_self ..

open scoped Classical in
lemma d_comm (a b : S) : p.d a b = p.d b a := p.price.d_comm ..

open scoped Classical in
lemma d_triangle (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  p.price.d_triangle ..

open scoped Classical in
lemma isPseudo : IsPseudo p.d := p.price.isPseudo

open scoped Classical in
lemma laws : WireLaws p.d := Price.Geometry.laws p.price

open scoped Classical in
lemma cat {t : ℝ} (ht : t ∈ Set.Icc 0 1) {a b m : S}
    (h : Between p.d a b m t) (z : S) :
    p.d m z ^ 2 ≤ (1-t)*p.d a z ^ 2 + t*p.d b z ^ 2 - t*(1-t)*p.d a b ^ 2 :=
  Price.Geometry.cat p.price ht h z

open scoped Classical in
lemma real_pair (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p.price.real (Layout.wire a b X) (wire X ℚ) = p.d a b * Real.log (Nat.card X) :=
  p.price.real_pair a b X

open scoped Classical in
lemma distances [Fintype S] : Distances S p.d :=
  ⟨p.W, p.price, p.respects, fun _ _ => rfl⟩

open scoped Classical in
/-- The modular price on `T` obtained by pulling back the price along `f : T → S`. -/
def pull (f : T → S) : MPrice T :=
  ⟨_, p.price.pull f, Preserves.pull p.preserves f⟩

open scoped Classical in
@[simp] lemma pull_val (f : T → S) [Finite X] (L : Layout T X) (t : X → ℚ) :
    (p.pull f).price.val L t = p.price.val (L.map f) t := rfl

open scoped Classical in
@[simp] lemma pull_d (f : T → S) (a b : T) :
    (p.pull f).d a b = p.d (f a) (f b) := p.price.pull_d ..

open scoped Classical in
/-- The modular price obtained by scaling the underlying price by the positive real `r`. -/
def scale (r : ℝ) (hr : 0 < r) : MPrice S :=
  ⟨_, p.price.scaleTriv hr, Preserves.scale_triv p.preserves hr⟩

open scoped Classical in
@[simp] lemma scale_val (r : ℝ) (hr : 0 < r) [Finite X] (L : Layout S X) (t : X → ℚ) :
    (p.scale r hr).price.val L t = scaleBot r (p.price.val L t) := rfl

open scoped Classical in
@[simp] lemma scale_d (r : ℝ) (hr : 0 < r) (a b : S) :
    (p.scale r hr).d a b = r * p.d a b := rfl

open scoped Classical in
/-- Extension along a map of sites. -/
structure Extends (q : MPrice T) (f : S → T) (p : MPrice S) : Prop where
  api : q.price.Extends f p.price

open scoped Classical in
theorem Extends.refl : p.Extends id p := ⟨Price.Extends.refl _⟩

variable {p} {f : S → T} {q : MPrice T}

open scoped Classical in
theorem Extends.val (h : q.Extends f p)
    [Finite X] (L : Layout S X) (t : X → ℚ) :
    q.price.val (L.map f) t = p.price.val L t := h.api L t

open scoped Classical in
theorem Extends.d (h : q.Extends f p) (a b : S) :
    q.d (f a) (f b) = p.d a b := Price.Extends.d h.api a b

open scoped Classical in
theorem Extends.trans {r : MPrice U} {g : T → U} (hr : r.Extends g q)
    (hq : q.Extends f p) : r.Extends (g ∘ f) p :=
  ⟨Price.Extends.trans hr.api hq.api⟩

open scoped Classical in
theorem Extends.pull {a : U → T} {b : S → U}
    (h : q.Extends (a ∘ b) p) : (q.pull a).Extends b p :=
  ⟨Price.Extends.pull h.api⟩

open scoped Classical in
theorem Extends.congr (h : q.Extends f p) {f' : S → T}
    (he : ∀ x, q.d (f' x) (f x) = 0) :
    q.Extends f' p :=
  ⟨Price.Extends.congr h.api he⟩

variable {I : Type*}

open scoped Classical in
/-- Pointwise convergence of modular prices, including widths on
nonempty sets. -/
structure Converges (l : Filter I) (ps : I → MPrice S) (p : MPrice S) : Prop where
  val {X : Type} [Finite X] (L : Layout S X) (t : X → ℚ) :
    Tendsto (fun i => (ps i).price.val L t) l (𝓝 (p.price.val L t))
  d (a b : S) : Tendsto (fun i => (ps i).d a b) l (𝓝 (p.d a b))
  width (s : Finset S) : s.Nonempty → Tendsto (fun i => (ps i).W s) l (𝓝 (p.W s))

open scoped Classical in
/-- Pointwise compactness for modular prices. It suffices to give an
eventual upper bound per pair. -/
theorem compact (u : Ultrafilter I) (ps : I → MPrice S)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C) :
    ∃ p, Converges u ps p := by
  obtain ⟨W,p,hv,hd,hw⟩ := Price.compact u (fun i => (ps i).price) hb
  refine ⟨⟨W,p,?_⟩, hv, hd, hw⟩
  intro J _ g X Y _ _ L t M v h
  exact le_of_tendsto_of_tendsto' (hv _ _) (hv _ _) (fun i => (ps i).preserves g h)

open scoped Classical in
lemma Converges.extends_price {l : Filter I} [l.NeBot] {qs : I → MPrice T}
    (h : Converges l qs q) (he : ∀ᶠ i in l, (qs i).Extends f p) :
    q.Extends f p :=
  ⟨fun L t => tendsto_nhds_unique_of_eventuallyEq (h.val _ _) tendsto_const_nhds
    (he.mono (fun _ hi => hi.val L t))⟩

open scoped Classical in
/-- Project a closed condition to distances. -/
theorem closed_d (P : MPrice S → Prop)
    (hP : ∀ {J : Type} (u : Ultrafilter J) (ps : J → MPrice S) (p),
       Converges u ps p → (∀ᶠ i in u, P (ps i)) → P p) :
    IsClosed {d | ∃ p : MPrice S, P p ∧ p.d = d} := by
  rw [isClosed_iff_ultrafilter]
  intro d u h hu
  change ∀ᶠ d' in u, ∃ p : MPrice S, P p ∧ p.d = d' at hu
  have : Nonempty (MPrice S) := by obtain ⟨_,p,_⟩ := hu.exists; exact ⟨p⟩
  choose! ps hps using (fun d' (h : ∃ p : MPrice S, P p ∧ p.d = d') => h)
  have hh : Tendsto (fun i => (ps i).d) u (𝓝 d) :=
    (tendsto_id'.mpr h).congr' (hu.mono fun i hi => (hps i hi).2.symm)
  simp only [tendsto_pi_nhds] at hh
  obtain ⟨p,hp⟩ := compact u ps fun a b =>
    ⟨d a b + 1, (hh a b).eventually (ge_mem_nhds (lt_add_one _))⟩
  exact ⟨p,hP u ps p hp (hu.mono fun i hi => (hps i hi).1),
    funext (fun a => funext (fun b => tendsto_nhds_unique (hp.d _ _) (hh a b)))⟩

end MPrice

open scoped Classical in
theorem distances_iff [Fintype S] (d : Distance S) :
    Distances S d ↔ ∃ p : MPrice S, p.d = d := by
  constructor
  · rintro ⟨W,p,hp,h⟩
    exact ⟨⟨W,p,hp.preserves⟩, funext fun a => funext fun b => (h a b).symm⟩
  · rintro ⟨p,rfl⟩; exact p.distances

open scoped Classical in
theorem closed_distances (S : Type) [Fintype S] :
    IsClosed {d | Distances S d} := by
  simpa only [true_and, distances_iff] using
    MPrice.closed_d (fun _ : MPrice S => True) (fun _ _ _ _ _ => trivial)

open scoped Classical in
lemma Distances.pull [Fintype S] [Fintype T] {d : Distance S}
    (h : Distances S d) (f : T → S) : Distances T (d.pull f) := by
  obtain ⟨p,rfl⟩ := (distances_iff _).mp h
  exact (distances_iff _).mpr ⟨p.pull f, by ext; simp [Distance.pull]⟩

open scoped Classical in
lemma Distances.smul [Fintype S] {d : Distance S}
    (h : Distances S d) (r : ℝ) (hr : 0 < r) : Distances S (r • d) := by
  obtain ⟨p,rfl⟩ := (distances_iff _).mp h
  exact (p.scale r hr).distances

end OAI.NumberTheory.RankCircuits.Modular
