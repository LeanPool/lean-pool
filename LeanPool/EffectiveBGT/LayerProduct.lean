/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LayerLength

/-! A selected direction doubles the projected volume of the
sandwiched product. The outside factors need not commute. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Finset
open scoped Pointwise

variable {W H Q : Type} [Group W] [Group H] [CommGroup Q]
  [DecidableEq W] [DecidableEq H] [DecidableEq Q]
  {F G : Subgroup W} {π : W →* H} {f : W → Q} {x y a : W}
  {X Y S E D : Finset W} {c n d : ℕ}

open Classical in
/-- The product-set expansion bound for two short subsets of the same layer. -/
def Expands (π : W →* H) (S : Finset W) (F : Subgroup W) (n c : ℕ) (D : Finset W) :=
  ∀ X Y, Short S F n X → Short S F n Y →
    c * mass π X * mass π Y ≤ (mass π (X * D * Y)) ^ 2

namespace Layer
variable (p : Layer π F G f)
include p

open Classical in
omit [DecidableEq H] in
theorem inside (h : (X : Set W) ⊆ F) (k : (Y : Set W) ⊆ F) (e : a ∈ E)
    (l : (E : Set W) ⊆ F) (t : (D : Set W) ⊆ G) (x y : W) :
    {x * a} * (({(x * a)⁻¹} * fibre f X (f x) * {a}) * D * (fibre f Y (f y) * {y⁻¹})) * {y}
      ⊆ fibre f (X * (E * D) * Y) (f x * f a * f y) := by
  intro q hq
  obtain ⟨u0, hu0, b, hb, rfl⟩ := mem_mul.mp hq
  rw [mem_singleton.mp hb]
  obtain ⟨v0, hv0, w0, hw0, rfl⟩ := mem_mul.mp hu0
  rw [mem_singleton.mp hv0]
  obtain ⟨u1, hu1, t', ht', rfl⟩ := mem_mul.mp hw0
  obtain ⟨u2, hu2, d, hd, rfl⟩ := mem_mul.mp hu1
  obtain ⟨u3, hu3, r, hr, rfl⟩ := mem_mul.mp hu2
  rw [mem_singleton.mp hr]
  obtain ⟨b1, hb1, z, hz, rfl⟩ := mem_mul.mp hu3
  rw [mem_singleton.mp hb1]
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_mul.mp ht'
  rw [mem_singleton.mp hw]
  obtain ⟨hz', ez⟩ := mem_filter.mp hz
  obtain ⟨hv', ev⟩ := mem_filter.mp hv
  have eq : x * a * ((((x * a)⁻¹ * z * a) * d) * (v * y⁻¹)) * y = z * (a * d) * v := by simp
      [mul_assoc]
  rw [eq]
  refine mem_filter.mpr ⟨mul_mem_mul (mul_mem_mul hz' (mul_mem_mul e hd)) hv',?_⟩
  have r := l e
  have s := p.down (t hd)
  have q := F.mul_mem r s
  rw [p.mul (F.mul_mem (h hz') q) (k hv'), p.mul (h hz') q, p.mul r s,
    (p.ker s).mpr (t hd), mul_one, ez, ev]

open Classical in
theorem grow (one : 1 ∈ S) (sym : ∀ a ∈ S, a⁻¹ ∈ S) (h : Short S F n X)
    (k : Short S F n Y) (l : Short S F n E) (t : Short S G n D)
    (e : a ∈ E) (hx : x ∈ X) (hy : y ∈ Y)
    (ih : Expands π S G (4 * n) c D) :
    c * weight π f X (f x) * weight π f Y (f y) ≤
      (weight π f (X * (E * D) * Y) (f x * f a * f y)) ^ 2 := by
  have a1 := p.left one sym h l hx e
  have a2 := p.right one sym k hy
  have b := ih _ _ a1 a2
  rw [mass_right, mass_left, mass_right] at b
  apply b.trans
  apply Nat.pow_le_pow_left
  have v := mass_mono π (p.inside h.inside k.inside e l.inside t.inside x y)
  rw [mass_right, mass_left] at v
  exact v

open Classical in
theorem product (one : 1 ∈ S) (sym : ∀ a ∈ S, a⁻¹ ∈ S)
    (l : Short S F n E) (t : Short S G n D) (ec : E.Nonempty) (dc : D.Nonempty)
    (cp : 0 < c) (size : d ≤ 2) (step : 2 ≤ d → (E.image f).Nontrivial)
    (good : ∀ Z, Short S F (4 * n) Z → Clear (Z.image f))
    (ih : Expands π S G (4 * n) c D) : Expands π S F n (d ^ 2 * c) (E * D) := by
  intro X Y h k
  rcases X.eq_empty_or_nonempty with ex|nx
  · simp [ex, mass]
  rcases Y.eq_empty_or_nonempty with ey|ny
  · simp [ey, mass]
  let Z := X * (E * D) * Y
  have z : Short S F (4 * n) Z :=
    ((h.mul (l.mul (t.sub p.down))).mul k).mono one (by omega)
  rw [← p.sum h.inside, ← p.sum k.inside, ← p.sum z.inside]
  have sub : X.image f * E.image f * Y.image f ⊆ Z.image f := by
    intro w hw
    obtain ⟨l0, hl0, b, hb, rfl⟩ := mem_mul.mp hw
    obtain ⟨ax, hax, v, hv, rfl⟩ := mem_mul.mp hl0
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hax
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    obtain ⟨w, hw⟩ := dc
    have q := F.mul_mem (l.inside ha) (p.down (t.inside hw))
    refine mem_image.mpr ⟨_, mul_mem_mul (mul_mem_mul hx (mul_mem_mul ha hw)) hy,?_⟩
    rw [p.mul (F.mul_mem (h.inside hx) q) (k.inside hy), p.mul (h.inside hx) q,
      p.mul (l.inside ha) (p.down (t.inside hw)),
      (p.ker (p.down (t.inside hw))).mpr (t.inside hw), mul_one]
  apply weighted (nx.image f) (ny.image f) (ec.image f) ((good Z z).mono sub)
    size step _ _ _ (fun _ => weight_pos π f X) (fun _ => weight_pos π f Y) cp
  intro fx hfx fa hfa fy hfy
  refine ⟨sub (mul_mem_mul (mul_mem_mul hfx hfa) hfy),?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hfx
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hfa
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hfy
  exact p.grow one sym h k l t ha hx hy ih

end Layer

end BGT.Layers
