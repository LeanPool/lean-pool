/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Data.Stream.Init
public import Mathlib.Topology.Connected.LocallyPathConnected
public import LeanPool.LiYau.LocalHomPaths

/-! # Globalization of local group homomorphisms on simply connected groups -/

@[expose] public section

open Set Filter Topology
open scoped unitInterval
namespace LiYau.LocalHom
noncomputable section
variable {X Y : Type*} [TopologicalSpace X] [Group X] [IsTopologicalGroup X] [Group Y]
  {f : X → Y} {γ β : I → X} {g h : I → Y} {U : Set X} {a b : I}


omit [IsTopologicalGroup X] in
theorem connected_unique [PreconnectedSpace X] {g h : X → Y}
    (i : g 1 = h 1) (e : ∀ x, ∀ᶠ y in 𝓝 x, g y * (h y)⁻¹ = g x * (h x)⁻¹) : g = h := by
  let r := fun x => g x * (h x)⁻¹
  ext x
  have E : r x = r 1 := by
    refine PreconnectedSpace.induction₂' (fun s t => r s = r t) ?_
      ⟨fun _ _ _ a b => a.trans b⟩ x 1
    exact fun s => (e s).mono fun _ j => ⟨j.symm,j⟩
  exact mul_inv_eq_one.mp (E.trans (by simp [r,i]))

theorem local_unique [PreconnectedSpace X] {g h : X →* Y} (e : ⇑g =ᶠ[𝓝 1] ⇑h) : g = h := by
  suffices ⇑g = ⇑h from DFunLike.coe_injective this
  apply connected_unique (by simp)
  intro x
  have j := (continuous_const.mul continuous_id : Continuous (fun y : X => x⁻¹*y)).tendsto x
  simp only [Pi.mul_apply,inv_mul_cancel] at j
  filter_upwards [j.eventually e] with y hy
  change g (x⁻¹*y) = h (x⁻¹*y) at hy
  rw [map_mul,map_inv,map_mul,map_inv] at hy
  calc
    _ = g x * (g (x⁻¹*y)) * (h y)⁻¹ := by rw [map_mul,map_inv];group
    _ = _ := by rw [map_mul,map_inv,hy];group

variable [SimplyConnectedSpace X] (L : Law f U)

/-- Extend the local group map by transporting its values along paths from the identity. -/
def extend (L : Law f U) (x : X) := value L (PathConnectedSpace.somePath 1 x)

include L

theorem endpoint (c : Continuous γ) (p : γ 0 = 1) {x : X} (q : γ 1 = x)
    (j : Track f γ g 1) : extend L x = g 1 := by
  let β : Path 1 x := ⟨⟨γ,c⟩,p,q⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath 1 x) β
  exact (L.homotopy H).trans (congrFun ((L.track β.continuous).choose_spec.unique j) 1)

theorem identity : extend L 1 = 1 := by
  apply endpoint L (γ:=fun _ => 1) (g:=fun _ => 1) continuous_const rfl rfl
  exact ⟨rfl,fun _ _ => Eventually.of_forall fun _ _ => by simp [L.one]⟩

theorem increment (x y : X) (p : y ∈ pathComponentIn U 1) :
    extend L (x*y) = extend L x * f y := by
  let γ := PathConnectedSpace.somePath 1 x
  have l : JoinedIn U 1 y := p
  let β := l.somePath
  let w := fun t => γ t * β t
  have c : Continuous w := γ.continuous.mul β.continuous
  obtain ⟨g,i⟩ := L.track γ.continuous
  obtain ⟨h,j⟩ := L.track c
  have a := L.close γ.continuous c i j (by simp [w]) (fun t => by
    simp [w,β])
  rw [endpoint L c (by simp [w]) (by simp [w]) j,
    endpoint L γ.continuous γ.source γ.target i]
  simpa [w] using a

variable [LocallyPathConnectedSpace X]

theorem extend_mul (x y : X) : extend L (x*y) = extend L x * extend L y := by
  suffices (fun z => extend L (x*z)) = fun z => extend L x * extend L z from congrFun this y
  apply connected_unique (by simp [identity L])
  intro z
  have j := (continuous_const.mul continuous_id : Continuous (fun y : X => z⁻¹*y)).tendsto z
  simp only [Pi.mul_apply,inv_mul_cancel] at j
  filter_upwards [j.eventually (pathComponentIn_mem_nhds L.nhds)] with w hw
  have a := increment L (x*z) (z⁻¹*w) hw
  have b := increment L z (z⁻¹*w) hw
  rw [mul_assoc,mul_inv_cancel_left] at a
  rw [mul_inv_cancel_left] at b
  rw [a,b]
  group

theorem global : ∃ g : X →* Y, ⇑g =ᶠ[𝓝 1] f := by
  refine ⟨⟨⟨extend L,identity L⟩,extend_mul L⟩,?_⟩
  filter_upwards [pathComponentIn_mem_nhds L.nhds] with x hx
  simpa [identity L] using increment L 1 x hx

end
end LiYau.LocalHom
