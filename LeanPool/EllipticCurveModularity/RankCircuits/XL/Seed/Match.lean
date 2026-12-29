/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Dispatcher

/-! # Matching roots of unity with p-th roots of tokens -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open Gal Function North NumberField Filter Topology

variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K]
variable {a : Gal.Anchor p} {S T : Finset Nat.Primes}

namespace Dispatcher
variable (d : Dispatcher a S K)

open scoped Classical in
local notation "k" => ZMod p

open scoped Classical in
/-- The additive character `x ↦ ζ_p ^ x` from `ZMod p` to `p`-th roots of unity. -/
def spark (x : k) : QB := North.zeta p ^ x.val

open scoped Classical in
lemma strong (p : Nat.Primes) : IsPrimitiveRoot (North.zeta p) p :=
  primitive_zeta p.prop.pos.ne'

open scoped Classical in
lemma spark_nat (n : ℕ) : spark (n : k) = North.zeta p ^ n := by
  rw [spark,ZMod.val_natCast]
  simpa only [← (strong p).eq_orderOf] using pow_mod_orderOf (North.zeta p) n

open scoped Classical in
lemma spark_zero : spark (0 : k) = 1 := by simp [spark]

open scoped Classical in
lemma spark_add (x y : k) : spark (x+y) = spark x * spark y := by
  rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,← Nat.cast_add]
  simp only [spark_nat,pow_add]

open scoped Classical in
lemma spark_ne (x : k) : spark x ≠ 0 := pow_ne_zero _ ((strong p).ne_zero p.prop.pos.ne')

open scoped Classical in
lemma spark_sub (x y : k) : spark (x-y) = spark x / spark y := by
  rw [eq_div_iff (spark_ne _),← spark_add,sub_add_cancel]

open scoped Classical in
lemma spark_pow (x : k) : spark x ^ (p:ℕ) = 1 := by
  rw [spark,pow_right_comm,(strong p).pow_eq_one,one_pow]

open scoped Classical in
lemma spark_inj : Injective (spark (p := p)) :=
  fun x y h ↦ by
    rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,
      (strong p).pow_inj x.val_lt y.val_lt h]

open scoped Classical in
lemma spark_move (x : k) (g : GQ) :
    g (spark x) = spark ((cycl₁ p g).val * x) := by
  rw [← ZMod.natCast_zmod_val (cycl₁ p g).val,← ZMod.natCast_zmod_val x,
    ← Nat.cast_mul,spark_nat,spark_nat,pow_mul,map_pow,cycl₁_pow _ _ (strong p).pow_eq_one]

open scoped Classical in
lemma den_cycl {g} (h : g ∈ d.b.den) : cycl₁ p g = 1 := by
  rw [← d.det,(d.ker _).mpr h,map_one,map_one]

open scoped Classical in
lemma fixed_spark {g} (h : g ∈ d.b.den) (x : k) : g (spark x) = spark x := by
  rw [spark_move,d.den_cycl h,Units.val_one,one_mul]

open scoped Classical in
/-- The embedding into the local field at `q` obtained by applying `g⁻¹` and then `via q`. -/
def view (q : Nat.Primes) (g : GQ) : QB →+* QL q :=
  (via q).comp (g⁻¹).toRingEquiv.toRingHom

open scoped Classical in
lemma view_mul (q t g x) : view q (t*g) (t x) = view q g x := by
  change via q ((t*g)⁻¹ (t x)) = _
  rw [mul_inv_rev,AlgEquiv.mul_apply,show t⁻¹ (t x)=x by simp]; rfl

open scoped Classical in
lemma spark_norm (q g) (x : k) : ‖view q g (spark x)‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one p.prop.pos.ne').mp
  rw [← norm_pow,← map_pow,spark_pow,map_one,norm_one,one_pow]

open scoped Classical in
/-- Under the embedding `view q g`, both `x` and `y` have norm `1` and `x - y` has norm at most `r`.
-/
structure Close (q : Nat.Primes) (g : GQ) (r : ℝ) (x y : QB) : Prop where
  left : ‖view q g x‖ = 1
  right : ‖view q g y‖ = 1
  bound : ‖view q g (x-y)‖ ≤ r

namespace Close
variable {q : Nat.Primes} {g : GQ} {r : ℝ} {x y z w : QB}

open scoped Classical in
lemma make (lt : r < 1) (h : ‖view q g y‖ = 1)
    (b : ‖view q g (x - y)‖ ≤ r) : Close q g r x y := by
  refine ⟨?_,h,b⟩
  have t := (b.trans_lt lt).trans_eq h.symm
  rw [← sub_add_cancel x y,map_add,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm t.ne,
    max_eq_right t.le,h]

open scoped Classical in
lemma symm (e : Close q g r x y) : Close q g r y x :=
  ⟨e.right,e.left,by rw [← neg_sub,map_neg,norm_neg]; exact e.bound⟩

open scoped Classical in
lemma trans (e : Close q g r x y) (f : Close q g r y z) : Close q g r x z :=
  ⟨e.left,f.right,by
    rw [show x-z=x-y+(y-z) by abel,map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le e.bound f.bound)⟩

open scoped Classical in
lemma mono (e : Close q g r x y) {s} (le : r ≤ s) : Close q g s x y :=
  ⟨e.left,e.right,e.bound.trans le⟩

open scoped Classical in
lemma ne (e : Close q g r x y) : x ≠ 0 := by
  rintro rfl; simpa using e.left

open scoped Classical in
lemma mul (e : Close q g r x y) (f : Close q g r z w) : Close q g r (x*z) (y*w) := by
  refine ⟨by rw [map_mul,norm_mul,e.left,f.left,one_mul],
    by rw [map_mul,norm_mul,e.right,f.right,one_mul],?_⟩
  rw [show x*z-y*w=(x-y)*z+y*(z-w) by ring,map_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ ?_)
  · rw [map_mul,norm_mul,f.left,mul_one]; exact e.bound
  · rw [map_mul,norm_mul,e.right,one_mul]; exact f.bound

open scoped Classical in
lemma inv (e : Close q g r x y) : Close q g r x⁻¹ y⁻¹ :=
  ⟨by rw [map_inv₀,norm_inv,e.left,inv_one],by rw [map_inv₀,norm_inv,e.right,inv_one],by
    rw [show x⁻¹ - y⁻¹ = (y-x)/x/y by field_simp [e.ne,e.symm.ne],
      map_div₀,map_div₀,norm_div,norm_div,e.left,e.right,div_one,div_one]
    exact e.symm.bound⟩

open scoped Classical in
lemma div (e : Close q g r x y) (f : Close q g r z w) : Close q g r (x/z) (y/w) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact e.mul f.inv

open scoped Classical in
lemma self (hr : 0 ≤ r) (h : ‖view q g x‖ = 1) : Close q g r x x :=
  ⟨h,h,by simp [hr]⟩

open scoped Classical in
lemma pow (e : Close q g r x y) (n : ℕ) : Close q g r (x^n) (y^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    exact self ((norm_nonneg _).trans e.bound) (by simp)
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul e

open scoped Classical in
lemma move (e : Close q g r x y) (t : GQ) : Close q (t*g) r (t x) (t y) :=
  ⟨by rw [view_mul,e.left],by rw [view_mul,e.right],by rw [← map_sub,view_mul]; exact e.bound⟩

open scoped Classical in
lemma separate (e : Close q g r x y) (s : Salvo K S p) (m : q ∈ S)
    (le : r ≤ s.radius) (power : x ^ (p : ℕ) = y ^ (p : ℕ)) : x = y := by
  have : Close q g r (x/y) 1 := by
    have t := e.div (self ((norm_nonneg _).trans e.bound) e.right)
    rwa [div_self e.symm.ne] at t
  rw [← div_eq_one_iff_eq e.symm.ne]
  exact (view q g).injective (by
    rw [map_one]
    refine s.avoid q m _ ?_ (by simpa using this.bound.trans le)
    rw [← map_pow,div_pow,power,div_self (pow_ne_zero _ e.symm.ne),map_one])

end Close

open scoped Classical in
/-- A radius `r` below `s.radius`, small enough that tokens within `r` of `1` lie in the new
subgroup of `s`. -/
structure Tuning (s : Salvo K S p) where
  /-- The chosen radius. -/
  r : ℝ
  pos : 0 < r
  lt : r < 1
  le : r ≤ s.radius
  enter : ∀ x : Token K, Soft S r (x.raw-1) → x ∈ s.new.U

open scoped Classical in
lemma tuning (s : Salvo K S p) : Nonempty (Tuning s) := by
  obtain ⟨r,h,e⟩ := s.new.open_ball
  obtain ⟨t,p,l⟩ := exists_between (lt_min zero_lt_one (lt_min h s.pos))
  rw [lt_min_iff,lt_min_iff] at l
  exact ⟨⟨t,p,l.1,l.2.2.le,fun x h ↦ e x (h.mono l.2.1.le)⟩⟩

variable {s : Salvo K S p} (u : Tuning s)

open scoped Classical in
/-- The prime `p` regarded as an element of `S`. -/
def station : S := ⟨p,d.hm⟩

open scoped Classical in
lemma gate (x : Token K)
    (h : ∀ (q : S) g, Close q.val g u.r (d.b x.raw) 1) : x ∈ s.new.U := by
  refine u.enter x fun q m b ↦ ?_
  obtain ⟨g,rfl⟩ := d.b.trans b
  have e := (h ⟨q,m⟩ g⁻¹).bound
  change ‖via q (g⁻¹⁻¹ _)‖ ≤ _ at e
  rw [inv_inv] at e
  change ‖via q (g (d.b _))‖ ≤ _
  rw [map_sub d.b,map_one]; exact e

open scoped Classical in
lemma familiar (x : Token K) (m : x ∈ s.old.U) (q : S) g :
    Close q.val g s.radius (d.b x.raw) 1 :=
  ⟨s.old.calm x m q.prop (g⁻¹ • d.b),by simp,by
    have e := s.thin x m q.prop (g⁻¹ • d.b)
    change ‖via q.val (g⁻¹ (d.b _))‖ ≤ _ at e
    rw [map_sub d.b,map_one] at e; exact e⟩

open scoped Classical in
/-- Some signed token over `m` has a `p`-th root close at every `q ∈ S` to the root of unity given
by `z q g`. -/
def Match (z : S → GQ → k) (m : s.Circle T) :=
  ∃ (y : QB) (x : Token K), s.Sign T x m ∧ y^(p:ℕ) = d.b x.raw ∧
    ∀ (q : S) g, Close q.val g u.r y (spark (z q g))

namespace Match
variable {d u} {z z' : S → GQ → ZMod p} {m m' : s.Circle T}

open scoped Classical in
lemma sub (h : d.Match u z m) (h' : d.Match u z' m') : d.Match u (z-z') (m-m') := by
  obtain ⟨y,x,sign,pow,close⟩ := h
  obtain ⟨y',x',sign',pow',close'⟩ := h'
  exact ⟨y/y',x-x',sign.sub sign',by rw [div_pow,pow,pow',Token.sub,map_div₀],fun q g ↦ by
    rw [Pi.sub_apply,Pi.sub_apply,spark_sub]; exact (close q g).div (close' q g)⟩

open scoped Classical in
lemma move (h : d.Match u z m) (t : GQ) (v : k)
    (e : ∀ q g, z' q (t * g) = (cycl₁ p t).val * z q g - v) :
    d.Match u z' (s.twirl T (d.send t) m) := by
  obtain ⟨y,x,sign,pow,close⟩ := h
  refine ⟨t y / spark v,_,sign.act _,?_,?_⟩
  · rw [div_pow,spark_pow,div_one,← map_pow,pow,tokens_raw,(d.sends _).apply]
  · intro q g
    rw [← mul_inv_cancel_left t g,e,spark_sub,← spark_move]
    exact ((close _ _).move t).div (.self u.pos.le (spark_norm ..))

open scoped Classical in
lemma zero (h : d.Match u 0 m) : m = 0 := by
  obtain ⟨y,x,sign,pow,close⟩ := h
  simp only [Pi.zero_apply,spark_zero] at close
  have inv (t) (mt : t ∈ d.b.den) : t y = y := by
    have c := (close d.station 1).move t
    rw [map_one,mul_one] at c
    exact (c.trans (close _ _).symm).separate s d.station.prop u.le (by
      rw [← map_pow,pow]; exact DFunLike.congr_fun mt x.raw)
  obtain ⟨r,rfl⟩ := (d.b.foreign _).mp inv
  let a := Token.of r (fun e ↦ (close d.station 1).ne (by rw [e,map_zero]))
  exact sign.zero.mpr ⟨a,s.puff.le (d.gate u a close),
    Token.ext (d.b.injective (by rw [Token.nsmul,map_pow]; exact pow.symm))⟩

open scoped Classical in
lemma unique (h : d.Match u z m) (h' : d.Match u z m') : m = m' := by
  have e := h.sub h'
  rw [sub_self] at e
  exact sub_eq_zero.mp e.zero

open scoped Classical in
lemma blind (h : d.Match u z (0 : s.Circle T)) (e : z d.station 1 = 0) : z = 0 := by
  obtain ⟨y,x,sign,pow,close⟩ := h
  obtain ⟨w,m,rfl⟩ := sign.zero.mp rfl
  rw [Token.nsmul,map_pow] at pow
  have c := (close d.station 1).mono u.le
  rw [e,spark_zero] at c
  have ey := (c.trans (d.familiar w m _ _).symm).separate s d.station.prop le_rfl pow
  subst y
  funext q g
  exact spark_inj (((((close q g).mono u.le).symm.trans (d.familiar w m _ _)).separate
    s q.prop le_rfl (by rw [spark_pow,one_pow])).trans spark_zero.symm)

open scoped Classical in
lemma inject (h : d.Match u z m) (h' : d.Match u z' m)
    (e : z d.station 1 = z' d.station 1) : z = z' := by
  have c := h.sub h'
  rw [sub_self] at c
  exact sub_eq_zero.mp (c.blind (sub_eq_zero.mpr e))

end Match
end Dispatcher
end OAI.NumberTheory.RankCircuits.XL.Seed
