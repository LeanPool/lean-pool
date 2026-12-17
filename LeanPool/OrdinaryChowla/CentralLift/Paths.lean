/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Propagate
public import LeanPool.OrdinaryChowla.Paths.Reaches

/-! # The marked comparison rule and the branch identities

The path relation records only nonconstant central coefficients. Right
horizontal factors are constant, so their alternating products contribute
only to degree zero. Paths have at most three comparisons, each scaled by
one additional prime. The uniqueness hypothesis concerns a single direct
comparison and a path on exactly the same two inputs.
-/

@[expose] public section
noncomputable section

/-! ## The numerical losses in four strong and seven weak moves -/

section

open Finset Chowla.Clusters
namespace Chowla.CentralLift.System.Ready

variable {α ι : Type*} {F : System α ι} {C σ θ : ℝ} {i j : ℕ}

lemma pos (h : F.Ready C σ θ) : 0 < F.N := zero_lt_one.trans_le h.hN

lemma weak_pos (h : F.Ready C σ θ) : 0 < F.weak := Real.rpow_pos_of_pos h.pos _

lemma weak_one (h : F.Ready C σ θ) : F.weak ≤ 1 := h.hθ.trans h.upper

lemma theta_pos (h : F.Ready C σ θ) : 0 < θ := h.weak_pos.trans_le h.hθ

lemma nonneg (h : F.Ready C σ θ) : 0 ≤ C :=
  (by norm_num : (0 : ℝ) ≤ 1 / 10).trans (F.base_ge.trans h.hC)

lemma radius (h : F.Ready C σ θ) (i : ℕ) : F.base ≤ F.radii C i :=
  h.hC.trans (F.radii_ge h.nonneg i)

lemma small (h : F.Ready C σ θ) (hi : i ≤ 11) :
    F.Small (F.grow (F.outer (F.radii C i))) :=
  F.small_mono (F.monotone (F.outer_mono (F.radii_mono h.nonneg hi))) h.hsmall

lemma big (h : F.Ready C σ θ) : 8 ≤ F.N ^ ((28 : ℝ) / 1000) := by
  have he := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h.hbig 3
  rw [← Real.rpow_mul_natCast h.pos.le] at he
  calc
    _ = (2 : ℝ) ^ 3 := by norm_num
    _ ≤ _ := he
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)

lemma weak_half (h : F.Ready C σ θ) : F.N ^ ((-4 : ℝ) / 10000) ≤ F.weak / 2 := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  refine (mul_le_mul_of_nonneg_left h.hbig (Real.rpow_nonneg h.pos.le _)).trans ?_
  rw [← Real.rpow_add h.pos, show (-4 : ℝ) / 10000 + 3 / 10000 = -1 / 10000 by norm_num]
  exact le_rfl

lemma lower (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((995 : ℝ) / 1000) ≤ F.size σ θ i j := by
  have hN := h.pos
  let z := F.N ^ ((-4 : ℝ) / 10000)
  have hz : 0 ≤ z := Real.rpow_nonneg h.pos.le _
  have hz' : z ≤ θ / 2 := h.weak_half.trans (div_le_div_of_nonneg_right h.hθ (by norm_num))
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hi' : (i : ℝ) ≤ 4 := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ 7 := by exact_mod_cast hj
  calc
    _ ≤ F.weak * F.N * z ^ i * z ^ j := by
      unfold z System.weak Frame.weak
      rw [← Real.rpow_mul_natCast hN.le, ← Real.rpow_mul_natCast hN.le,
        show F.N ^ ((-1 : ℝ) / 10000) * F.N = F.N ^ ((-1 : ℝ) / 10000 + 1) by
          rw [Real.rpow_add hN, Real.rpow_one],
        ← Real.rpow_add hN, ← Real.rpow_add hN]
      exact Real.rpow_le_rpow_of_exponent_le h.hN (by linarith only [hi', hj'])
    _ ≤ _ := by
      unfold size
      apply mul_le_mul _ (pow_le_pow_left₀ hz h.weak_half j) (by positivity) (by positivity)
      apply mul_le_mul _ (pow_le_pow_left₀ hz hz' i) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right h.hσ hN.le

lemma large (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((99 : ℝ) / 100) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (99 : ℝ) / 100 ≤ 995 / 1000)).trans
    (h.lower hi hj)

lemma sufficient (h : F.Ready C σ θ) (hi : i ≤ 4) (hj : j ≤ 7) :
    F.N ^ ((989 : ℝ) / 1000) ≤ F.size σ θ i j :=
  (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989 : ℝ) / 1000 ≤ 99 / 100)).trans
    (h.large hi hj)

lemma size_pos (h : F.Ready C σ θ) (i j : ℕ) : 0 < F.size σ θ i j := by
  have hθ := h.theta_pos
  have hσ := h.weak_pos.trans_le h.hσ
  have hw := h.weak_pos
  have hn := h.pos
  unfold size
  positivity

lemma width_threshold (h : F.Ready C σ θ) : F.occupancy < F.threshold := by
  have ht := Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num : (989 : ℝ) / 1000 ≤ 99 / 100)
  have hk : (2 : ℝ) * F.occupancy < F.threshold :=
    h.hwidth.trans_le (ht.trans (Nat.le_ceil _))
  have h' : 2 * F.occupancy < F.threshold := by exact_mod_cast hk
  omega

end Chowla.CentralLift.System.Ready

end

/-! ## Transport through the four strong and six weak graph steps -/

section

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.System

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : System α ι)
variable {C σ θ ξ m m' : ℝ} {V S : Finset α} {E E' Es Ew : Edges α}
variable {T Ts Tw : α → α → ℝ} {i p q r n : ℕ} {x y : α}

omit [DecidableEq α] in
/-- A selected edge suffices for a matched pair of clusters, without
any restriction on the route used to reach the source. -/
theorem matched_at (h : F.Ready C σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hg : F.Gate E E' V r ξ (F.radii C i))
    (hξ : 0 ≤ ξ) (hm : F.N ^ ((99 : ℝ) / 100) ≤ m)
    (hm' : F.N ^ ((989 : ℝ) / 1000) ≤ m') (hstep : m' = ξ * m / 2)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p, q) ∈ E' x y)
    (hr : F.reached r (F.radii C i) m x) :
    F.Matched E r p q x y (F.radii C (i + 1)) m' := by
  classical
  obtain ⟨K, hK, hg⟩ := hg
  obtain ⟨hxy', hgood, huse⟩ := hg hx hy hxy
  obtain ⟨A, hA, hz, hsize⟩ := hr
  have hpos : 0 ≤ F.N ^ ((989 : ℝ) / 1000) := Real.rpow_nonneg h.pos.le _
  have hij : i ≤ 11 := by omega
  rw [hstep, radii_succ]
  exact F.step he (h.radius i) (h.small hij) h.big h.hwidth hxy'
    hgood hK huse hξ hm (by linarith) hA hz hsize

omit [DecidableEq α] in
/-- Propagation in a graph of positive transitions, allowing a vertex to
remain fixed at any step. -/
theorem propagate_segment {a : ℕ} {m : ℕ → ℝ}
    (h : F.Ready C σ θ) (he : F.Respects E)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hlen : a + n ≤ 11)
    (hg : ∀ i < n, F.Gate E E' V r ξ (F.radii C (a + i)))
    (ht : ∀ ⦃x y⦄, 0 < T x y → Link E' V x y)
    (hl : ∀ i ≤ n, F.N ^ ((99 : ℝ) / 100) ≤ m i)
    (hm : ∀ i < n, m (i + 1) = ξ * m i / 2)
    (hstart : ∀ x ∈ S, F.reached r (F.radii C a) (m 0) x)
    (hx : Paths.Reaches T S n x) :
    F.reached r (F.radii C (a + n)) (m n) x := by
  classical
  induction n generalizing x with
  | zero => exact hstart x hx
  | succ n ih =>
    have hn : n < n + 1 := Nat.lt_succ_self n
    have hprev : ∀ y, Paths.Reaches T S n y → F.reached r (F.radii C (a + n)) (m n) y :=
      fun _ hy => ih (by omega) (fun i hi => hg i (by omega))
        (fun i hi => hl i (by omega)) (fun i hi => hm i (by omega)) hy
    rcases hx with hx | ⟨y, hy, hxy⟩
    · obtain ⟨A, hA, hz, hsize⟩ := hprev x hx
      have hm0 := (Real.rpow_nonneg h.pos.le _).trans (hl n hn.le)
      have hdecr : m (n + 1) ≤ m n := by
        rw [hm n hn]
        linarith only [mul_le_mul_of_nonneg_right hξ' hm0, hm0]
      exact ⟨A, F.cluster_relax hA (F.radii_mono h.nonneg (by omega)), hz, hdecr.trans hsize⟩
    · obtain ⟨hyV, hxV, ⟨p, q⟩, hE⟩ := ht hxy
      have hlow := (Real.rpow_le_rpow_of_exponent_le h.hN
        (by norm_num : (989 : ℝ) / 1000 ≤ 99 / 100)).trans (hl (n + 1) le_rfl)
      obtain ⟨_, B, _, hB, _, hz, _, hsize, _⟩ := F.matched_at h he (by omega : a + n ≤ 10)
        (hg n hn) hξ (hl n hn.le) hlow (hm n hn) hyV hxV hE (hprev y hy)
      exact ⟨B, hB, hz, hsize⟩

omit [DecidableEq α] in
/-- A four-step strong route followed by a six-step weak route. -/
theorem propagate (h : F.Ready C σ θ) (he : F.Respects E)
    (hgs : ∀ i < 4, F.Gate E Es V r θ (F.radii C i))
    (hgw : ∀ i < 6, F.Gate E Ew V r F.weak (F.radii C (4 + i)))
    (hs : ∀ ⦃x y⦄, 0 < Ts x y → Link Es V x y)
    (hw : ∀ ⦃x y⦄, 0 < Tw x y → Link Ew V x y)
    (hstart : ∀ x ∈ S, F.reached r C (σ * F.N) x)
    (hx : ∃ y, Paths.Reaches Ts S 4 y ∧ Paths.Reaches Tw {y} 6 x) :
    F.reached r (F.radii C 10) (F.size σ θ 4 6) x := by
  classical
  obtain ⟨y, hy, hx⟩ := hx
  have hfirst : F.reached r (F.radii C 4) (F.size σ θ 4 0) y := by
    exact F.propagate_segment (a := 0) (m := fun i => F.size σ θ i 0) h he
      h.theta_pos.le h.upper (by decide) (fun i hi => by simpa using hgs i hi) hs
      (fun _ hi => h.large hi (by decide)) (fun _ _ => F.size_strong _ _ _ _)
      (fun z hz => by simpa using hstart z hz) hy
  exact F.propagate_segment (a := 4) (m := fun j => F.size σ θ 4 j) h he
    h.weak_pos.le h.weak_one (by decide) hgw hw
    (fun j hj => h.large le_rfl (by omega)) (fun _ _ => F.size_weak _ _ _ _)
    (fun z hz => (mem_singleton.mp hz).symm ▸ hfirst) hx

open scoped Classical in
omit [DecidableEq α] in
/-- The seventh weak step retains matching preimages for the comparison
of the two chosen roots. -/
theorem matched_last (h : F.Ready C σ θ) (he : F.Respects E)
    (hg : F.Gate E Ew V r F.weak (F.radii C 10))
    (hx : x ∈ V) (hy : y ∈ V) (hxy : (p, q) ∈ Ew x y)
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    F.Matched E r p q x y (F.radii C 11) (F.size σ θ 4 7) :=
  F.matched_at h he le_rfl hg h.weak_pos.le (h.large le_rfl (by decide))
    (h.sufficient le_rfl le_rfl) (F.size_weak σ θ 4 6) hx hy hxy hr

/-- At a reached regular vertex the regular union contains the incoming
and every outgoing cluster, simultaneously. -/
theorem last_union (h : F.Ready C σ θ)
    (hreg : F.Regular (F.radii C 11) F.threshold (x, r))
    (hr : F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    let U := F.through (F.radii C 11) F.threshold (x, r)
    (x, r) ∈ U ∧ F.Cluster F.limit U ∧
      ∀ T, F.Cluster (F.radii C 11) T → (x, r) ∈ T →
        F.size σ θ 4 7 ≤ (T.card : ℝ) → T ⊆ U := by
  obtain ⟨S, hS, hs, hsize⟩ := hr
  have hS' := F.cluster_relax hS (F.radii_mono h.nonneg (by decide : 10 ≤ 11))
  have hm := F.pos.threshold_le.mpr ((h.large le_rfl (by decide : 6 ≤ 7)).trans hsize)
  refine ⟨F.subset_through hS' hm hs hs, F.cluster_relax (F.through_cluster hreg) h.hsmall, ?_⟩
  intro T hT hz ht
  exact F.subset_through hT (F.pos.threshold_le.mpr ((h.large le_rfl le_rfl).trans ht)) hz

end Chowla.CentralLift.System

end

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

/-- Marked horizontal uniqueness, in the form used for one lift.
Path n x y a b A compares g_x(at) to g_y(bt) through n links. -/
structure Marked {α ι : Type*} (F : System α ι) where
  /-- Exceptional prime labels at each vertex of the marked system. -/
  bad : α → Finset ℕ
  /-- Path relation recording both endpoint scales and the resulting central coefficients. -/
  Path : ℕ → α → α → ℕ → ℕ → Coeff → Prop
  one : ∀ ⦃x y p q r c A⦄, p ∈ F.P → q ∈ F.P → r ∈ F.P →
    F.Comp F.limit (x, p) (y, q) c A → Path 1 x y (q * r) (p * r) (shift r A)
  append : ∀ ⦃n x y z a b d A B⦄, n ≤ 2 → Path n x y a b A → Path 1 y z b d B →
    Path (n + 1) x z a d (A + B)
  unique : ∀ ⦃n x y p q b A B⦄, n ≤ 3 → p ∈ F.P → q ∈ F.P →
    p ∉ bad x → q ∉ bad x → Path 1 x y (p * q) b A → Path n x y (p * q) b B →
    ∀ i : ℕ, 0 < i → i ≤ F.pos.d → A i = B i

namespace Marked

variable {α ι : Type*} {F : System α ι} (M : Marked F)
    {p q r s k : ℕ} {x y x' y' : α} {A B D L : Coeff} {a b c e : Hor ι}

/-- Triangle comparison. Repeated r=s is allowed and gives consistency
between different members with a common label. -/
lemma triangle (hk : k ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (hxr : r ∉ M.bad x) (hxs : s ∉ M.bad x)
    (hA : F.Comp F.limit (x, k) (x', r) a A)
    (hB : F.Comp F.limit (x, k) (y', s) b B)
    (hL : F.Comp F.limit (x', r) (y', s) e L) :
    Level F.pos.d k (shift r B - shift s A) := by
  have h₁ := M.one hk hr hs hA
  have h₂ := M.one hr hs hk hL
  rw [Nat.mul_comm s k, Nat.mul_comm r k] at h₂
  have hthree := M.append (by decide : 1 ≤ 2) h₁ h₂
  have hd := M.one hk hs hr hB
  rw [Nat.mul_comm s r] at hd
  intro i hi hdi
  have h := M.unique (by decide : 1 + 1 ≤ 3) hr hs hxr hxs hd hthree i hi hdi
  rw [Pi.sub_apply, h, Pi.add_apply, add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- The direct edge and the route via two matching branches. -/
lemma square (hk : k ∈ F.P) (hr : r ∈ F.P) (hp : p ∈ F.P) (hq : q ∈ F.P)
    (hxq : q ∉ M.bad x) (hxr : r ∉ M.bad x)
    (hD : F.Comp F.limit (x, p) (y, q) c D)
    (hA : F.Comp F.limit (x, k) (x', r) a A)
    (hB : F.Comp F.limit (y, k) (y', r) b B)
    (hL : F.Comp F.limit (x', p) (y', q) e L) :
    Level F.pos.d k (shift r D - shift q A + shift p B) := by
  have hd := M.one hp hq hr hD
  have h₁ := M.one hk hr hq hA
  have h₂ := M.one hp hq hk hL
  have h₃ := M.one hr hk hp (F.reverse hB)
  rw [Nat.mul_comm r q] at h₁
  rw [Nat.mul_comm q k] at h₂
  rw [Nat.mul_comm k p, Nat.mul_comm r p] at h₃
  have hpath := M.append (by decide : 1 + 1 ≤ 2) (M.append (by decide : 1 ≤ 2) h₁ h₂) h₃
  intro i hi hdi
  have h := M.unique (by decide : 1 + 1 + 1 ≤ 3) hq hr hxq hxr hd hpath i hi hdi
  rw [Pi.add_apply, Pi.sub_apply, h]
  refine ⟨L i, ?_⟩
  simp only [Pi.add_apply, shift, Pi.neg_apply]
  ring

end Marked
end Chowla.CentralLift
