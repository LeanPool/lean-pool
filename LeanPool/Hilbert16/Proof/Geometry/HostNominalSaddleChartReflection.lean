/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData

/-! # Independent reflections of the two nominal saddle coordinates

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
Both signs are constant in the parameters. All analytic chart data survive, including
the inverse chart, the factorized original field, and both confinement clauses.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily
open Hilbert16Target (Plane)

/-- Reflect either nominal saddle coordinate while retaining the whole chart interface.

Source: §2.4, lines 253–280, the orientation step in the omitted neighborhood construction.
DAG: G11B_HostNominalSaddleChartReflection.
Proof: the diagonal map with entries ε and δ is a smooth linear involution preserving
the symmetric coordinate square. Precompose each chart by it, postcompose each inverse
by it, and pull back both factor functions. The chain rule preserves the factorized
field because the diagonal reflection commutes with its two scalar factors. Reflect
the scalar half-orbits as well; their physical paths are unchanged and absolute-value
bounds are unchanged. The image of the coordinate square is unchanged, so the original
confinement clauses apply and the reflected zero coordinate is again zero. -/
theorem HostNominalSaddleChartData.reflect
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k) (ε δ : ℝ)
    (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) :
    ∃ C' : HostNominalSaddleChartData D₀ k,
      C'.W = C.W ∧ C'.radius = C.radius ∧ C'.c = C.c ∧
      (∀ p z, C'.H p z = C.H p (ε * z.1, δ * z.2)) ∧
      (∀ p z, (C'.H p).symm z =
        (ε * ((C.H p).symm z).1, δ * ((C.H p).symm z).2)) ∧
      (∀ p z, C'.A p z = C.A p (ε * z.1, δ * z.2)) ∧
      (∀ p z, C'.B p z = C.B p (ε * z.1, δ * z.2)) := by
  have hεmul (x : ℝ) : ε * (ε * x) = x := by rcases hε with rfl | rfl <;> ring
  have hδmul (x : ℝ) : δ * (δ * x) = x := by rcases hδ with rfl | rfl <;> ring
  have hεabs : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hδabs : |δ| = 1 := by rcases hδ with rfl | rfl <;> norm_num
  let R : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun z ↦ (ε * z.1, δ * z.2)
      invFun := fun z ↦ (ε * z.1, δ * z.2)
      left_inv := fun z ↦ by simp [hεmul, hδmul]
      right_inv := fun z ↦ by simp [hεmul, hδmul]
      map_add' := fun z z' ↦ by ext <;> simp [mul_add]
      map_smul' := fun t z ↦ by ext <;> simp [smul_eq_mul] <;> ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hR (z : ℝ × ℝ) : R z = (ε * z.1, δ * z.2) := rfl
  let box := Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius
  have hεI {x : ℝ} (hx : x ∈ Ioo (-C.radius) C.radius) :
      ε * x ∈ Ioo (-C.radius) C.radius := by
    rcases hε with rfl | rfl <;> simp only [one_mul, neg_one_mul]
    · exact hx
    · constructor <;> linarith [hx.1, hx.2]
  have hδI {x : ℝ} (hx : x ∈ Ioo (-C.radius) C.radius) :
      δ * x ∈ Ioo (-C.radius) C.radius := by
    rcases hδ with rfl | rfl <;> simp only [one_mul, neg_one_mul]
    · exact hx
    · constructor <;> linarith [hx.1, hx.2]
  have hRB : MapsTo R box box := fun z hz ↦ ⟨hεI hz.1, hδI hz.2⟩
  let H := fun p ↦ R.toHomeomorph.transOpenPartialHomeomorph (C.H p)
  let A := fun p z ↦ C.A p (R z)
  let B := fun p z ↦ C.B p (R z)
  have hH (p) (z) : H p z = C.H p (R z) := rfl
  have hstableAxis (p) (x : ℝ) : H p (ε * x, 0) = C.H p (x, 0) := by
    simp only [hH, hR, hεmul, mul_zero]
  have hunstableAxis (p) (x : ℝ) : H p (0, δ * x) = C.H p (0, x) := by
    simp only [hH, hR, hδmul, mul_zero]
  obtain ⟨hW, h0, hsub, hr, hc, hsrc, hchart, hinv, hA, hB, hfield,
    hstable, hunstable, hforward, hbackward⟩ := C.valid
  have htransport : ContDiff ℝ ∞
      (fun z : Parameters s × (ℝ × ℝ) ↦ (z.1, R z.2)) :=
    contDiff_fst.prodMk (R.contDiff.comp contDiff_snd)
  have hslice (p) (hp : p ∈ C.W) (z) (hz : z ∈ box) :
      HasFDerivAt (C.H p) (fderiv ℝ (C.H p) z) z := by
    have hh := (hchart.contDiffAt
      ((hW.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨hp, hz⟩)).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    exact (hh.differentiableAt (by simp)).hasFDerivAt
  refine ⟨⟨C.W, C.radius, C.c, H, A, B, ?_⟩,
    rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  dsimp only
  refine ⟨hW, h0, hsub, hr, hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨fun z hz ↦ (hsrc p hp).1 (hRB hz), by rw [hH, map_zero, (hsrc p hp).2]⟩
  · exact hchart.comp htransport.contDiffOn (fun z hz ↦ ⟨hz.1, hRB hz.2⟩)
  · apply R.symm.contDiff.comp_contDiffOn
    apply hinv.mono
    rintro z ⟨hp, y, hy, heq⟩
    exact ⟨hp, R y, hRB hy, heq⟩
  · exact hA.comp htransport.contDiffOn (fun z hz ↦ ⟨hz.1, hRB hz.2⟩)
  · exact hB.comp htransport.contDiffOn (fun z hz ↦ ⟨hz.1, hRB hz.2⟩)
  · intro p hp
    refine ⟨by simpa only [A, B, map_zero] using (hfield p hp).1, ?_⟩
    intro z hz
    obtain ⟨ha, hb, hd⟩ := (hfield p hp).2 (R z) (hRB hz)
    refine ⟨ha, hb, ?_⟩
    change fderiv ℝ (C.H p ∘ R) z _ = _
    rw [((hslice p hp (R z) (hRB hz)).comp z R.hasFDerivAt).fderiv]
    change fderiv ℝ (C.H p) (R z) (R (-z.1 * A p z, z.2 * B p z)) = _
    have hv : R (-z.1 * A p z, z.2 * B p z) =
        (-(R z).1 * C.A p (R z), (R z).2 * C.B p (R z)) := by
      simp only [hR, A, B]
      ext <;> dsimp only <;> ring
    rw [hv]
    exact hd
  · intro p hp a ha
    obtain ⟨u, hu0, hu, hlim⟩ := hstable p hp (ε * a) (hεI ha)
    refine ⟨fun t ↦ ε * u t, by simp only [hu0, hεmul], ?_, ?_⟩
    · intro t ht
      obtain ⟨hut, hud, hpath, hest⟩ := hu t ht
      refine ⟨hεI hut, ?_, ?_, ?_⟩
      · convert hud.const_mul ε using 1
        simp only [A, hR, hεmul, mul_zero]
        ring
      · simpa only [hstableAxis] using hpath
      · simpa only [abs_mul, hεabs, one_mul] using hest
    · simpa only [hstableAxis] using hlim
  · intro p hp a ha
    obtain ⟨v, hv0, hv, hlim⟩ := hunstable p hp (δ * a) (hδI ha)
    refine ⟨fun t ↦ δ * v t, by simp only [hv0, hδmul], ?_, ?_⟩
    · intro t ht
      obtain ⟨hvt, hvd, hpath, hest⟩ := hv t ht
      refine ⟨hδI hvt, ?_, ?_, ?_⟩
      · convert hvd.const_mul δ using 1
        simp only [B, hR, hδmul, mul_zero]
        ring
      · simpa only [hunstableAxis] using hpath
      · simpa only [abs_mul, hδabs, one_mul] using hest
    · simpa only [hunstableAxis] using hlim
  · intro p hp path hpath
    have hh := hforward p hp path (by
      intro t ht
      obtain ⟨⟨z, hz, heq⟩, hd⟩ := hpath t ht
      exact ⟨⟨R z, hRB hz, heq⟩, hd⟩)
    change δ * ((C.H p).symm (path 0)).2 = 0
    rw [hh, mul_zero]
  · intro p hp path hpath
    have hh := hbackward p hp path (by
      intro t ht
      obtain ⟨⟨z, hz, heq⟩, hd⟩ := hpath t ht
      exact ⟨⟨R z, hRB hz, heq⟩, hd⟩)
    change ε * ((C.H p).symm (path 0)).1 = 0
    rw [hh, mul_zero]

end Hilbert16.HostCyclicPassage
