/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbTop
public import LeanPool.MandelbrotLocalConnectivity.PbEE
public import LeanPool.MandelbrotLocalConnectivity.TnMB
public import LeanPool.MandelbrotLocalConnectivity.NcN
public import LeanPool.MandelbrotLocalConnectivity.TnOA

/-! # Nested satellite levels, I: one level

Paper proof: `notes-review/AL-proof.md`, 3.1. `Lv c n t t' y y' K` collects the facts on one level
of period `n`: the critical value sector `S = Sec` between the rays `t < t'` at `y`, the region
`S' = Sec'` between the two pairs of rays at `y` and `y'`,
and the little filled Julia set `K ∋ c`. `exists_lv`: they hold for `c ∈ Co n t t' r`, `c ≠ r`.
The *strip* number `i` is `f^i(S')`.
* `strip_off`: a point whose orbit does not meet `S` is in no strip;
* `strip_sub`: a connected set that meets the strip `i` and not its four boundary rays is in the
  strip (so the strip is the component between these rays);
* `star_strip`: the strip `i` does not meet the rays at the points of the orbit of `y`. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Rg
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb
open MLC.StarRot hiding St
open MLC.Tun (Po Co)
open MLC.Prim (fill)
open MLC.Btt (Rb)

/-- one level of period `n` around the critical value -/
structure Lv (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' : ℂ) (K : Set ℂ) : Prop where
  hc : c ∈ M
  two : 2 ≤ n
  A : Pb.SD c n y t t' y'
  X : ∃ Φ b ε N, Pb.Ctx c n y t t' y' K Φ b ε N
  Q : ∃ α, Pull (Rb c) (fill c) (f c) n y y' α t t'
  I : Tn.Inn c n t t' y K
  deep :
    ∀ m s s' v,
      Crit (Rb c) (fill c) (f c) m c v s s' →
        v ∈ Sec (Rb c) y t t' → v ∈ K → Tn.Deep n t t' m s s'
  kf : K = {z | z ∈ fill c ∧ ∀ k : ℕ, ((f c)^[n])^[k] z ∈ closure (Sec' (Rb c) n y y' t t')}
  kn : Tun.Kn c n = (f c)^[n - 1] '' K
  ren : MLC.Renorm c n

variable {c y y' : ℂ} {n : ℕ} {t t' : ℝ} {K : Set ℂ}

theorem exists_lv {r : ℂ} (P : Po n t t' r) (hc : c ∈ Co n t t' r) (hr : c ≠ r)
    (hy : Ld (Rb c) t y) : ∃ y' K, Lv c n t t' y y' K :=
  by
  obtain ⟨τ, T⟩ := Tn.dht _ _ _ _ P
  obtain ⟨x, hx⟩ : ∃ x : M, ((τ x : M) : ℂ) = c :=
    by
    have h := hc; rw [← T.img] at h
    obtain ⟨_, ⟨x, rfl⟩, h⟩ := h; exact ⟨x, h⟩
  have hx4 : x ≠ Tun.q4 := fun h => hr (by rw [← hx, h, T.root])
  have hH := T.cls x (Or.inl hx4)
  rw [hx] at hH
  obtain ⟨y₁, y', K, Φ, b, ε, N, α, U', U, e, ψ₀, N₀, H, A⟩ := Pb.exists_act P hc hr hH
  obtain rfl : y₁ = y := tendsto_nhds_unique A.D.crit.land hy
  obtain ⟨y₂, y₂', α₂, U₂, W, e₂, β, Z⟩ := Tn.exists_zero P hc hr
  obtain ⟨V₂, D₂⟩ := Z.D
  obtain rfl : y₂ = y₁ := tendsto_nhds_unique D₂.crit.land hy
  obtain rfl : y₂' = y' := tendsto_nhds_unique D₂.pull.land A.D.pull.land
  have hK : K = Kf (f c)^[n] U₂ := by rw [A.K_eq, A.D.Kf, D₂.Kf]
  refine ⟨y₂', K, A.X.hc, P.two_le, A.X.A, ⟨Φ, b, ε, N, A.X⟩, ⟨α, A.D.pull⟩,
    by rw [hK]; exact Tn.inn_zero Z, fun m s s' v C h1 h2 => ?_,
    by rw [A.K_eq, A.D.Kf], A.kn, Tn.renorm_off P hc hr⟩
  rw [hK] at h2
  exact Tn.deep_of P.two_le Z C h1 h2

/-- the strip number `i` -/
def Sp (c : ℂ) (n : ℕ) (t t' : ℝ) (y y' : ℂ) (i : ℕ) : Set ℂ := (f c)^[i] '' Sec' (Rb c) n y y' t t'

lemma iter_add (i j : ℕ) (z : ℂ) : (f c)^[i] ((f c)^[j] z) = (f c)^[i + j] z := by
  rw [Function.iterate_add_apply]

namespace Lv
variable (L : Lv c n t t' y y' K)
include L

lemma hn : 0 < n := L.A.C.hn
lemma fix : (f c)^[n] y = y := L.A.C.fix
lemma dyn : Dyn (Rb c) (fill c) (f c) (Gr c) := L.A.X
lemma maps : MapsTo (f c)^[n] (Sec' (Rb c) n y y' t t') (Sec (Rb c) y t t') := by
  obtain ⟨Φ, b, ε, N, X⟩ := L.X; exact X.maps
lemma map' : (f c)^[n] y' = y := by obtain ⟨α, Q⟩ := L.Q; exact Q.map'
lemma ne' : y' ≠ y := by obtain ⟨α, Q⟩ := L.Q; exact Q.ne
lemma sub : Sec' (Rb c) n y y' t t' ⊆ Sec (Rb c) y t t' := by
  obtain ⟨α, Q⟩ := L.Q; exact L.dyn.sec'_sub L.A.C Q
omit L in
lemma y_not : y ∉ Sec (Rb c) y t t' := fun h =>
  connectedComponentIn_subset _ _ h (Or.inl (Or.inl rfl))
lemma fix_mul (q : ℕ) : (f c)^[n * q] y = y :=
  by rw [Function.iterate_mul]; exact Function.iterate_fixed L.fix q

/-- the orbit of `y` does not meet the sector -/
lemma orb_not (j : ℕ) : (f c)^[j] y ∉ Sec (Rb c) y t t' := by
  by_cases h : (f c)^[j] y = y
  · rw [h]; exact y_not
  · exact L.A.C.orb j h

/-- **no point of an orbit outside of `S` is in a strip** -/
lemma strip_off {w : ℂ} (h : ∀ j, (f c)^[j] w ∉ Sec (Rb c) y t t') {i : ℕ} (hi : i ≤ n) :
    w ∉ Sp c n t t' y y' i := by
  rintro ⟨z, hz, rfl⟩
  refine h (n - i) ?_
  rw [iter_add, Nat.sub_add_cancel hi]; exact L.maps hz

lemma strip_open (i : ℕ) : IsOpen (Sp c n t t' y y' i) := by
  obtain ⟨Φ, b, ε, N, X⟩ := L.X; exact X.piece_open i
omit L in
lemma strip_conn (i : ℕ) : IsPreconnected (Sp c n t t' y y' i) :=
  isPreconnected_connectedComponentIn.image _
    (Pseudo.f_iter_diff c i).continuous.continuousOn
lemma strip_disj {i j : ℕ} (hij : i ≠ j) (hi : i < n) (hj : j < n) :
    Disjoint (Sp c n t t' y y' i) (Sp c n t t' y y' j) :=
  by
  obtain ⟨Φ, b, ε, N, X⟩ := L.X
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact X.orb_disj h hj hz hw e.symm
  · exact X.orb_disj h hi hw hz e

/-- the rays at the points of the orbit of `y` are outside of the strips -/
lemma star_strip {i : ℕ} (hi : i ≤ n) {j : ℕ} {θ : ℝ} (h : Ld (Rb c) θ ((f c)^[j] y)) :
    Disjoint (Sp c n t t' y y' i) (ry (Rb c) ((f c)^[j] y) θ) :=
  by
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hw
  have h1 := L.dyn.map_ry (n - i) hw
  rw [iter_add (n - i) i, Nat.sub_add_cancel hi, iter_add (n - i) j] at h1
  have h2 := L.dyn.ld_iter h (n - i)
  rw [iter_add (n - i) j] at h2
  exact disjoint_left.1 (L.dyn.orbit_ry L.A.hJ L.A.C _ h2) h1 (L.maps hz)

/--
**(J5)**: a connected set that meets the strip and not its four boundary rays is in the strip
-/
lemma strip_sub {i : ℕ} {T : Set ℂ} (hT : IsPreconnected T)
    (hne : (T ∩ Sp c n t t' y y' i).Nonempty)
    (h1 : Disjoint T (ry (Rb c) ((f c)^[i] y) (2 ^ i * t)))
    (h2 : Disjoint T (ry (Rb c) ((f c)^[i] y) (2 ^ i * t')))
    (h3 : Disjoint T (ry (Rb c) ((f c)^[i] y') (2 ^ i * (t + (t' - t) / 2 ^ n))))
    (h4 : Disjoint T (ry (Rb c) ((f c)^[i] y') (2 ^ i * (t' - (t' - t) / 2 ^ n)))) :
    T ⊆ Sp c n t t' y y' i := by
  obtain ⟨Φ, b, ε, N, X⟩ := L.X
  obtain ⟨α, Q⟩ := L.Q
  refine hT.subset_of_closure_inter_subset (L.strip_open i) hne ?_
  rintro _ ⟨h5, h6⟩
  obtain ⟨w, hw, rfl⟩ :=
    closure_minimal (image_mono subset_closure) (Pb.Ctx.piece_closed i isClosed_closure) h5
  refine ⟨w, L.dyn.closure_sec' L.A.C Q hw fun h => ?_, rfl⟩
  rcases h with (h | h) | h | h
  · exact disjoint_left.1 h1 h6 (L.dyn.map_ry i h)
  · exact disjoint_left.1 h2 h6 (L.dyn.map_ry i h)
  · exact disjoint_left.1 h3 h6 (L.dyn.map_ry i h)
  · exact disjoint_left.1 h4 h6 (L.dyn.map_ry i h)

/-! ## The angles of the strips -/

lemma δ_pos (i : ℕ) : 0 < 2 ^ i * ((t' - t) / 2 ^ n) := by
  have := L.A.C.lt
  have : 0 < t' - t := by linarith
  positivity

/-- the rays just after `2^i t` are in the strip `i` -/
lemma near {i : ℕ} {x s : ℝ} (h0 : 0 < x) (h1 : x < 2 ^ i * ((t' - t) / 2 ^ n))
    (hs : 0 < s) : Rb c (2 ^ i * t + x) s ∈ Sp c n t t' y y' i :=
  by
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have h2 : 0 < x / 2 ^ i := by positivity
  have h3 : x / 2 ^ i < (t' - t) / 2 ^ n := by rw [div_lt_iff₀ p]; linarith
  refine
    ⟨Rb c (t + x / 2 ^ i) (s / 2 ^ i),
      L.A.mem_sec' ⟨by linarith, by linarith⟩ (by positivity), ?_⟩
  rw [L.dyn.step_iter _ _ _ (by positivity)]; congr 1 <;> field_simp

/-- the rays just before `2^i t'` are in the strip `i` -/
lemma near' {i : ℕ} {x s : ℝ} (h0 : 0 < x) (h1 : x < 2 ^ i * ((t' - t) / 2 ^ n))
    (hs : 0 < s) : Rb c (2 ^ i * t' - x) s ∈ Sp c n t t' y y' i :=
  by
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have h2 : 0 < x / 2 ^ i := by positivity
  have h3 : x / 2 ^ i < (t' - t) / 2 ^ n := by rw [div_lt_iff₀ p]; linarith
  refine
    ⟨Rb c (t' - x / 2 ^ i) (s / 2 ^ i),
      Pb.up L.A ⟨by linarith, by linarith⟩ (by positivity), ?_⟩
  rw [L.dyn.step_iter _ _ _ (by positivity)]; congr 1 <;> field_simp

/-- the length of the gap at `f^i(y)` after the ray `2^i t` -/
def _root_.MLC.Rg.gp (t t' : ℝ) (i : ℕ) : ℝ := Int.fract (2 ^ i * t' - 2 ^ i * t)

omit L in
lemma gp_lt (i : ℕ) : gp t t' i < 1 := Int.fract_lt_one _

omit L in
lemma gp_eq (i : ℕ) : ∃ k : ℤ, 2 ^ i * t + gp t t' i = 2 ^ i * t' + k :=
  ⟨-⌊(2 : ℝ) ^ i * t' - 2 ^ i * t⌋, by rw [gp, Int.fract]; push_cast; ring⟩

lemma gp_pos {i : ℕ} (hi : i ≤ n) : 0 < gp t t' i :=
  by
  refine lt_of_le_of_ne (Int.fract_nonneg _) fun h => ?_
  obtain ⟨k, hk⟩ := gp_eq (t := t) (t' := t') i
  rw [← h, add_zero] at hk
  obtain ⟨a, ha⟩ := L.A.C.per
  obtain ⟨a', ha'⟩ := L.A.C.per'
  have e : (2 : ℝ) ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  have h2 : t' - t = ((a - a' - 2 ^ (n - i) * k : ℤ) : ℝ) :=
    by push_cast; rw [e] at ha ha'; linear_combination (-(2 : ℝ) ^ (n - i)) * hk + ha - ha'
  have h3 := L.A.ell
  rw [h2] at h3
  have h4 : (0 : ℤ) < a - a' - 2 ^ (n - i) * k := by exact_mod_cast h3.1
  have h5 : a - a' - 2 ^ (n - i) * k < (1 : ℤ) := by exact_mod_cast h3.2
  omega

lemma ld_u (i : ℕ) : Ld (Rb c) (2 ^ i * t) ((f c)^[i] y) := L.dyn.ld_iter L.A.C.land i
lemma ld_v (i : ℕ) : Ld (Rb c) (2 ^ i * t + gp t t' i) ((f c)^[i] y) := by
  obtain ⟨k, hk⟩ := gp_eq (t := t) (t' := t') i
  rw [hk]; exact L.dyn.ld_add k (L.dyn.ld_iter L.A.C.land' i)

lemma near_v {i : ℕ} {x s : ℝ} (h0 : 0 < x) (h1 : x < 2 ^ i * ((t' - t) / 2 ^ n))
    (hs : 0 < s) : Rb c (2 ^ i * t + gp t t' i - x) s ∈ Sp c n t t' y y' i :=
  by
  obtain ⟨k, hk⟩ := gp_eq (t := t) (t' := t') i
  rw [hk, show 2 ^ i * t' + k - x = 2 ^ i * t' - x + k by ring, L.dyn.add _ _ hs];
  exact L.near' h0 h1 hs

/-- the two arcs of the strip are disjoint -/
lemma two_le_gp {i : ℕ} (hi : i < n) : 2 * (2 ^ i * ((t' - t) / 2 ^ n)) ≤ gp t t' i :=
  by
  by_contra! h
  have hw := L.gp_pos hi.le
  obtain ⟨n1, n2, n3, n4, n5⟩ := Pb.num L.A
  set x := gp t t' i / 2 with hx
  have p : (0 : ℝ) < 2 ^ i := by positivity
  have h0 : 0 < x := by positivity
  have h1 : x < 2 ^ i * ((t' - t) / 2 ^ n) := by linarith
  have h2 : 0 < x / 2 ^ i := by positivity
  have h3 : x / 2 ^ i < (t' - t) / 2 ^ n := by rw [div_lt_iff₀ p]; linarith
  obtain ⟨k, hk⟩ := gp_eq (t := t) (t' := t') i
  obtain ⟨Φ, b, ε, N, X⟩ := L.X
  have e : (f c)^[i] (Rb c (t + x / 2 ^ i) 1) = (f c)^[i] (Rb c (t' - x / 2 ^ i) 1) :=
    by
    rw [L.dyn.step_iter _ _ _ one_pos, L.dyn.step_iter _ _ _ one_pos, ←
      L.dyn.add (2 ^ i * (t' - x / 2 ^ i)) k (by positivity)]
    congr 1
    have : 2 ^ i * (x / 2 ^ i) = x := by field_simp
    rw [mul_add, mul_sub, this]; linarith
  have e2 :=
    X.inj_i hi (subset_closure (L.A.mem_sec' ⟨by linarith, by linarith⟩ one_pos))
      (subset_closure (Pb.up L.A ⟨by linarith, by linarith⟩ one_pos)) e
  obtain ⟨-, m, hm⟩ := (L.dyn.inj _ _ _ _ one_pos one_pos).1 e2
  have h6 : (0 : ℝ) < m := by linarith
  have h7 : (m : ℝ) < 1 := by linarith
  have h6 : 0 < m := by exact_mod_cast h6
  have h7 : m < 1 := by exact_mod_cast h7
  omega

/-- **neighbours**: no ray at `f^i(y)` between `2^i t` and `2^i t'` -/
lemma gap {i : ℕ} (hi : i ≤ n) {θ : ℝ} (h : Ld (Rb c) θ ((f c)^[i] y)) :
    θ ∉ Ioo (2 ^ i * t) (2 ^ i * t + gp t t' i) :=
  by
  rintro ⟨h1, h2⟩
  have hf : Int.fract (θ - 2 ^ i * t) = θ - 2 ^ i * t :=
    Int.fract_eq_self.2 ⟨by linarith, by linarith [gp_lt (t := t) (t' := t') i]⟩
  have hne : ∀ j < n - i, (f c)^[j] ((f c)^[i] y) ≠ 0 := fun j _ => by
    rw [iter_add]
    exact L.A.O.ne _
  have hm := L.dyn.mem_iter L.A.C.mem i
  have a1 :=
    L.dyn.order_iter L.A.hJ hm hne (L.ld_u i) h (L.dyn.ld_iter L.A.C.land' i)
      (by rw [hf]; change _ < gp t t' i; linarith)
  have a2 :=
    L.dyn.order_iter L.A.hJ hm hne (L.ld_u i) (L.ld_u i) h
      (by rw [sub_self, Int.fract_zero, hf]; linarith)
  rw [sub_self, Int.fract_zero] at a2
  have e : (2 : ℝ) ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hi]
  obtain ⟨a, ha⟩ := L.A.C.per
  obtain ⟨a', ha'⟩ := L.A.C.per'
  have e2 :
    (2 : ℝ) ^ (n - i) * (2 ^ i * t') - 2 ^ (n - i) * (2 ^ i * t) =
      t' - t + ((a' - a : ℤ) : ℝ) :=
    by rw [← mul_assoc, ← mul_assoc, ← e, ha, ha']; push_cast; ring
  rw [e2, Int.fract_add_intCast] at a1
  have a3 :=
    L.A.O.min (n - i + i) _ _ (by rw [← iter_add]; exact L.dyn.ld_iter (L.ld_u i) (n - i))
      (by rw [← iter_add]; exact L.dyn.ld_iter h (n - i)) a2
  linarith

end Lv

/-! ## Separation of angles -/

open MLC.Nc (An InA SepA)

lemma _root_.MLC.Nc.InA.shift {A : Set ℝ} {u v : ℝ} (h : InA A u v) (k : ℤ) :
    InA A (u + k) (v + k) := fun x hx =>
  by
  obtain ⟨m, h1, h2⟩ := h x hx
  exact ⟨m + k, by push_cast; constructor <;> linarith⟩

lemma _root_.MLC.Nc.InA.mono {A : Set ℝ} {u v u' v' : ℝ} (h : InA A u v) (h1 : u' ≤ u)
    (h2 : v ≤ v') : InA A u' v' := fun x hx =>
  by
  obtain ⟨m, h3, h4⟩ := h x hx
  exact ⟨m, h1.trans_lt h3, h4.trans_le h2⟩

/-- complementary arcs are disjoint -/
lemma _root_.MLC.Nc.InA.not {A : Set ℝ} {u v : ℝ} (hA : A.Nonempty) (h1 : InA A u v)
    (h2 : InA A v (u + 1)) : False :=
  by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨m, a1, a2⟩ := h1 x hx
  obtain ⟨k, b1, b2⟩ := h2 x hx
  have c1 : (m : ℝ) < k := by linarith
  have c2 : (k : ℝ) < m + 1 := by linarith
  have c1 : m < k := by exact_mod_cast c1
  have c2 : k < m + 1 := by exact_mod_cast c2
  omega

section
variable {r : ℝ → ℝ → ℂ} {A B : Set ℝ} {y z : ℂ}

lemma _root_.MLC.Nc.SepA.symm (hadd : ∀ (θ : ℝ) (n : ℤ) (y : ℂ), Ld r θ y → Ld r (θ + n) y)
    (h : SepA r y A B) : SepA r y B A :=
  by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  refine
    ⟨v, u + 1, h2, by simpa using hadd u 1 y h1, h4, by linarith, h6, by
      simpa using h5.shift 1⟩

/-- **transitivity**: if `y` separates `A` from `B`, and `z` separates `y` from `B`, then `z`
separates `A` from `B` -/
lemma _root_.MLC.Nc.SepA.trans (hB : B.Nonempty) (h : SepA r y A B) (h' : SepA r z (An r y) B)
    : SepA r z A B := by
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨u', v', k1, k2, k3, k4, k5, k6⟩ := h'
  refine ⟨u', v', k1, k2, k3, k4, ?_, k6⟩
  obtain ⟨m, a1, a2⟩ := k5 u h1
  obtain ⟨k, b1, b2⟩ := k5 v h2
  -- `v + m` or `v + m - 1` is in the arc
  have h7 : k = m ∨ k = m - 1 := by
    have c1 : (k : ℝ) < m + 1 := by linarith
    have c2 : (m : ℝ) - 2 < k := by linarith
    have c1 : k < m + 1 := by exact_mod_cast c1
    have c2 : m - 2 < k := by exact_mod_cast c2
    omega
  rcases h7 with rfl | rfl
  · exact (h5.shift k).mono a1.le b2.le
  · exfalso
    push_cast at b1 b2
    have := (h6.shift (m - 1)).mono (u' := u') (v' := v') (by push_cast; linarith)
        (by push_cast; linarith)
    exact Nc.InA.not hB this k6
end

/-- a connected set off two rays at `y` stays in one arc -/
lemma arc_of {r : ℝ → ℝ → ℂ} {K : Set ℂ} (E : Ex r K) (hJ : Fib.Janiszewski) {y : ℂ}
    (hy : y ∈ K) {A B : ℝ} (hA : Ld r A y) (hB : Ld r B y) (h1 : A < B) (h2 : B < A + 1)
    {T : Set ℂ} (hT : IsPreconnected T) (dA : Disjoint T (ry r y A))
    (dB : Disjoint T (ry r y B)) {θ₁ s₁ θ s : ℝ} (hs₁ : 0 < s₁) (hs : 0 < s)
    (h3 : θ₁ ∈ Ioo A B) (h4 : r θ₁ s₁ ∈ T) (h5 : r θ s ∈ T) : ∃ k : ℤ, θ + k ∈ Ioo A B :=
  by
  obtain ⟨k, ⟨hk1, hk2⟩, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos θ A
  rw [zsmul_eq_mul, mul_one] at hk1 hk2
  have h6 : r (θ + k) s ∈ T := by rw [E.add _ _ hs]; exact h5
  have e1 : θ + k ≠ A := fun e => disjoint_left.1 dA h6 (Or.inr ⟨s, hs, by rw [e]⟩)
  have e2 : θ + k ≠ B := fun e => disjoint_left.1 dB h6 (Or.inr ⟨s, hs, by rw [e]⟩)
  refine ⟨k, lt_of_le_of_ne hk1 e1.symm, ?_⟩
  by_contra! h7
  refine
    E.sep hJ hA hB (fun θ t ht h => E.esc θ t ht (h ▸ hy)) h1 h2 h3
      ⟨lt_of_le_of_ne h7 e2.symm, hk2⟩ hs₁ hs hT h4 h6 fun z hz h => ?_
  rcases h with h | h
  exacts [disjoint_left.1 dA hz h, disjoint_left.1 dB hz h]

namespace Lv
variable (L : Lv c n t t' y y' K)
include L

/-- **a ray in the strip `i` is in the gap at `f^i(y)`** -/
lemma ang_in {i : ℕ} (hi : i < n) {θ s : ℝ} (hs : 0 < s)
    (h : Rb c θ s ∈ Sp c n t t' y y' i) :
    ∃ k : ℤ, θ + k ∈ Ioo (2 ^ i * t) (2 ^ i * t + gp t t' i) :=
  by
  have hw := L.gp_pos hi.le
  have hd := L.δ_pos i
  have h2 := L.two_le_gp hi
  refine
    arc_of L.dyn.toEx L.A.hJ (L.dyn.mem_iter L.A.C.mem i) (L.ld_u i) (L.ld_v i)
      (by linarith) (by linarith [gp_lt (t := t) (t' := t') i]) (strip_conn i)
      (L.star_strip hi.le (L.ld_u i)) (L.star_strip hi.le (L.ld_v i)) one_pos hs (θ₁ :=
      2 ^ i * t + 2 ^ i * ((t' - t) / 2 ^ n) / 2) ⟨by linarith, by linarith⟩
      (L.near (by linarith) (by linarith) one_pos) h

/-- **a ray in another strip at the same point is outside of the gap** -/
lemma ang_out {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (e : (f c)^[i] y = (f c)^[j] y) {θ s : ℝ} (hs : 0 < s)
    (h : Rb c θ s ∈ Sp c n t t' y y' j) :
    ∃ k : ℤ, θ + k ∈ Ioo (2 ^ i * t + gp t t' i) (2 ^ i * t + 1) :=
  by
  have hw := L.gp_pos hi.le
  have hw1 := gp_lt (t := t) (t' := t') i
  have hd := L.δ_pos j
  have hu1 : Ld (Rb c) (2 ^ i * t + 1) ((f c)^[i] y) := by
    simpa using
      L.dyn.ld_add 1
        (L.ld_u i)
          -- the ray `2^j t` is outside of the gap
  obtain ⟨k, ⟨hk1, hk2⟩, -⟩ :=
    existsUnique_add_zsmul_mem_Ico one_pos (2 ^ j * t) (2 ^ i * t)
  rw [zsmul_eq_mul, mul_one] at hk1 hk2
  have hl : Ld (Rb c) (2 ^ j * t + k) ((f c)^[i] y) := by rw [e]; exact L.dyn.ld_add k (L.ld_u j)
  have h1 := L.gap hi.le hl
  have h0 : 2 ^ j * t + k ≠ 2 ^ i * t := fun h0 => by
    -- then `2^i t = 2^j t` mod 1
    obtain ⟨m, hm⟩ := L.A.C.per
    rcases lt_or_gt_of_ne hij with h | h
    · refine L.A.C.exact (n - j + i) (by omega) (by omega) (m + 2 ^ (n - j) * k) ?_
      have e : (2 : ℝ) ^ n = 2 ^ (n - j) * 2 ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj.le]
      push_cast; rw [pow_add]; rw [e] at hm; linear_combination -(2 : ℝ) ^ (n - j) * h0 + hm
    · refine L.A.C.exact (n - i + j) (by omega) (by omega) (m - 2 ^ (n - i) * k) ?_
      have e : (2 : ℝ) ^ n = 2 ^ (n - i) * 2 ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hi.le]
      push_cast; rw [pow_add]; rw [e] at hm; linear_combination (2 : ℝ) ^ (n - i) * h0 + hm
  have h2 : 2 ^ i * t + gp t t' i ≤ 2 ^ j * t + k := by
    by_contra! h2
    exact h1 ⟨lt_of_le_of_ne hk1 h0.symm, h2⟩
  -- A ray just after it.
  obtain ⟨x, hx0, hx⟩ :
    ∃ x, 0 < x ∧ x < min (2 ^ j * ((t' - t) / 2 ^ n)) (2 ^ i * t + 1 - (2 ^ j * t + k)) :=
    exists_between (lt_min hd (by linarith))
  obtain ⟨hx1, hx2⟩ := lt_min_iff.1 hx
  refine
    arc_of L.dyn.toEx L.A.hJ (L.dyn.mem_iter L.A.C.mem i) (L.ld_v i) hu1 (by linarith)
      (by linarith) (strip_conn j) (L.star_strip hj.le (L.ld_v i)) (L.star_strip hj.le hu1)
      one_pos hs (θ₁ := 2 ^ j * t + k + x) ⟨by linarith, by linarith⟩ ?_ h
  rw [show 2 ^ j * t + k + x = 2 ^ j * t + x + k by ring, L.dyn.add _ _ one_pos];
  exact L.near hx0 hx1 one_pos

end Lv
end MLC.Rg
