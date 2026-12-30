/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Exp.Center

/-! Uniform native site activity mass with the physical anchor and the
original anisotropic activation exponent retained. -/

@[expose] public section

namespace C183Local
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
/-- The colored atoms with the specified physical anchor. -/
def rootsAt (B : Mark L) {R : ℕ} (r : R ≤ L) (x : Point L) : Finset (Atom B r) :=
  univ.filter (fun root=>physicalAnchor root.val.1=x)

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem native_anchored_colored_count (B : Mark L) {R : ℕ} (r : R ≤ L)
    (x : Point L) (q : ℕ) :
    ((rootsAt B r x).filter (fun v=>atomPerimeter v=q)).card≤2*64^q := by
  let F := (rootsAt B r x).filter (fun v=>atomPerimeter v=q)
  change F.card≤_
  have sub : F.image Subtype.val⊆(anchoredPockets r x q)×ˢ(univ : Finset Bool) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have hx := (mem_filter.mp hv).1
    have hq := (mem_filter.mp hv).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,v.property.1,
      (mem_filter.mp hx).2,hq⟩,mem_univ _⟩
  rw [←card_image_of_injective F Subtype.val_injective]
  calc
    _≤((anchoredPockets r x q)×ˢ(univ : Finset Bool)).card := card_le_card sub
    _=(anchoredPockets r x q).card*2 := by simp
    _≤_ := by simpa only [Nat.mul_comm 2 (64^q)] using
      Nat.mul_le_mul_right 2 (original_anchor_count_at_most_64_power r x q)

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
/-- The prefactor in the local bound on tilted activity mass at one site. -/
def nativeSiteConstant (ζ : ℝ) : ℝ := 4*64^4*Real.exp (4*ζ)

open Classical Finset Filter Topology C183Cold C183Dipole C183Walls C183Color in
open C183Coeff C183Compat C183Reach C183Rooted C183Exp in
theorem native_site_activity_mass {β J t ζ : ℝ} (hβ : 0 ≤ β) (t0 : 0 ≤ t)
    (L4 : 4 ≤ L) {R : ℕ} (r : R ≤ L) (a B : Mark L) (x : Point L)
    (small : 64 * Real.exp (ζ - β * (2 * (J - t))) ≤ 1 / 2) :
    (∑ v∈rootsAt B r x,nativeTiltedAbsAtom β J t ζ a v)≤
      nativeSiteConstant ζ*Real.exp (-β*(8*J-4*t)) := by
  let F := rootsAt B r x
  let f (q : ℕ) := ∑ v∈F.filter (fun v=>atomPerimeter v=q),nativeTiltedAbsAtom β J t ζ a v
  let C : ℝ := 2*64^4*Real.exp (-β*(8*J-4*t)+ζ*4)
  let ρ : ℝ := 64*Real.exp (ζ-β*(2*(J-t)))
  have fib := sum_fiberwise_of_maps_to (s:=F) (t:=range R) (g:=atomPerimeter)
    (fun y _=>mem_range.mpr (canonical_native_perimeter L4 y.property.1).2)
    (nativeTiltedAbsAtom β J t ζ a)
  have eq : (∑ v∈F,nativeTiltedAbsAtom β J t ζ a v)=∑ q∈range R,f q := fib.symm
  have vanish : ∑ q∈range 4,f q=0 := by
    apply sum_eq_zero
    intro q hq
    have em : F.filter (fun v=>atomPerimeter v=q)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h : (gridCuts v.val.1).card=q := (mem_filter.mp hv).2
      have b := (canonical_native_perimeter L4 v.property.1).1
      have g := mem_range.mp hq
      omega
    unfold f
    rw [em,sum_empty]
  by_cases low : R≤4
  · have em : F=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v _
      have b := canonical_native_perimeter L4 v.property.1
      omega
    change (∑ v∈F,nativeTiltedAbsAtom β J t ζ a v)≤_
    rw [em,sum_empty]
    unfold nativeSiteConstant
    positivity
  have parts : (∑ q∈range R,f q)=∑ k∈range (R-4),f (4+k) := by
    calc
      _=(∑ q∈range (4+(R-4)),f q) := by congr 2; omega
      _=_ := by rw [sum_range_add,vanish,zero_add]
  have bound (k : ℕ) : f (4+k)≤C*ρ^k := by
    let w := Real.exp (-β*(8*J-4*t)+ζ*(↑(4+k):ℝ)-
      β*(2*(J-t))*(↑(4+k)-4:ℝ))
    have act (v : Atom B r) (hv : v∈F.filter (fun v=>atomPerimeter v=4+k)) :
        nativeTiltedAbsAtom β J t ζ a v≤w := by
      have z : atomPerimeter v=4+k := (mem_filter.mp hv).2
      have h := native_weight_with_perimeter_reserve (J:=J) hβ t0 a B v.property.1 v.val.2 ζ
      change nativeTiltedAbsAtom β J t ζ a v≤Real.exp
        (-β*(8*J-4*t)+ζ*(atomPerimeter v:ℝ)-β*(2*(J-t))*(atomPerimeter v-4:ℝ)) at h
      rw [z] at h
      exact h
    have ex : -β*(8*J-4*t)+ζ*(↑(4+k):ℝ)-β*(2*(J-t))*(↑(4+k)-4)
        =(-β*(8*J-4*t)+ζ*4)+(k:ℝ)*(ζ-β*(2*(J-t))) := by push_cast; ring
    calc
      f (4+k)≤∑ v∈F.filter (fun v=>atomPerimeter v=4+k),w := sum_le_sum act
      _=((F.filter (fun v=>atomPerimeter v=4+k)).card:ℝ)*w := by simp [nsmul_eq_mul]
      _≤(2*64^(4+k))*w := mul_le_mul_of_nonneg_right
        (by exact_mod_cast native_anchored_colored_count B r x (4+k)) (by unfold w; positivity)
      _=C*ρ^k := by unfold w C ρ; rw [ex,Real.exp_add,Real.exp_natCast_mul,pow_add,mul_pow]; ring
  change (∑ v∈F,nativeTiltedAbsAtom β J t ζ a v)≤_
  rw [eq,parts]
  calc
    _≤∑ k∈range (R-4),C*ρ^k := sum_le_sum (fun k _=>bound k)
    _=C*(∑ k∈range (R-4),ρ^k) := by rw [mul_sum]
    _≤C*2 :=
      mul_le_mul_of_nonneg_left (bounded_geometric_row (ρ:=ρ) (by positivity) small _)
        (by positivity)
    _=_ := by unfold C nativeSiteConstant; rw [Real.exp_add]; ring_nf

end
end C183Local
