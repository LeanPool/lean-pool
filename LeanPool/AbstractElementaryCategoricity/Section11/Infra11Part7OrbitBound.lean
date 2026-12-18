/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.GLObjectCode
public import LeanPool.AbstractElementaryCategoricity.Section11.TiledOrbitBound
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part5Comp

/-!
- result: Proposition 11.7, uniform system-orbit bound (Stage B4)
- source: source/openai-tex/build/sections/11-geometric-systems.tex:397-408

The bound is the cardinality of a fixed `Type u` of joint records. It depends only on the
arity, finite shape and chosen template, not on the receiving level. Categoricity transfers
the bound from a Hausdorff-order presentation to every pointed uniform system, including
systems whose named pieces are not those of the presentation.
-/

@[expose] public section

namespace AEC
section

universe u
open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {D : MinimalData K}
  {n : ℕ} {L : Set (Finset (Fin n))} {ι : Type u}

/-- Pull back an orbit identification along an actual system isomorphism. -/
theorem SamePointedSystemOrbit.of_iso {μ : Cardinal.{u}}
    (hc : Lemma115Comp D n L μ) {X Y : GeometricSystem K n L}
    {PX : X.IsPointed D} {PY : Y.IsPointed D}
    (hX : X.UniformAt μ) (_hY : Y.UniformAt μ)
    (f : PointedSystemMap PX PY) (g : PointedSystemMap PY PX)
    (hgf : ∀ t x, g.onVertex t (f.onVertex t x) = x)
    (hfg : ∀ t y, f.onVertex t (g.onVertex t y) = y)
    (xs ys : ι → Σ t, (X.vertex t).carrier)
    (h : SamePointedSystemOrbit PY
      (fun i => ⟨(xs i).1, f.onVertex (xs i).1 (xs i).2⟩)
      (fun i => ⟨(ys i).1, f.onVertex (ys i).1 (ys i).2⟩)) :
    SamePointedSystemOrbit PX xs ys := by
  obtain ⟨a, b, hba, hab, hmatch⟩ := h
  obtain ⟨fa, hfa⟩ := hc _ _ _ _ _ _ hX f a
  obtain ⟨fag, hfag⟩ := hc _ _ _ _ _ _ hX fa g
  obtain ⟨fb, hfb⟩ := hc _ _ _ _ _ _ hX f b
  obtain ⟨fbg, hfbg⟩ := hc _ _ _ _ _ _ hX fb g
  have hfag' t x : fag.onVertex t x = g.onVertex t (a.onVertex t (f.onVertex t x)) := by
    rw [hfag, hfa]; rfl
  have hfbg' t x : fbg.onVertex t x = g.onVertex t (b.onVertex t (f.onVertex t x)) := by
    rw [hfbg, hfb]; rfl
  refine ⟨fag, fbg, ?_, ?_, ?_⟩
  · intro t x
    rw [hfbg', hfag', hfg, hba, hgf]
  · intro t x
    rw [hfag', hfbg', hfg, hab, hgf]
  · intro i
    have hi := congrArg (fun z : Σ t, (Y.vertex t).carrier =>
      (⟨z.1, g.onVertex z.1 z.2⟩ : Σ t, (X.vertex t).carrier)) (hmatch i)
    simpa only [hfag', hgf] using hi

/-- At any fixed arity, all sufficiently large categorical levels have one set-sized orbit
bound. In particular this does not restrict eligible cardinals to regular ones. -/
theorem infra_11_7_orbit_bound (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls : ls K ≤ D.lam0)
    {n : ℕ} {L : Set (Finset (Fin n))} (hL : Admissible n L) (ι : Type u) :
    ∃ b B : Cardinal.{u}, ∀ μ, b ≤ μ → GLCategoricalAt D n L μ →
      ∀ (X : GeometricSystem K n L) (PX : X.IsPointed D), X.UniformAt μ →
        ∀ {κ : Type u} (xs : κ → ι → Σ t, (X.vertex t).carrier),
          (∀ i j, i ≠ j → ¬ SamePointedSystemOrbit PX (xs i) (xs j)) → #κ ≤ B := by
  obtain ⟨T, b, hT, hmaps⟩ := proposition_11_6 K D hD hD0 hls hL
  obtain ⟨c, hc⟩ := infra_11_5_comp K D hD hls hL
  obtain ⟨labels, hlabels⟩ := Countable.exists_injective_nat (ActiveLabel L)
  let σ : ActiveLabel L ↪ ℕ := ⟨labels, hlabels⟩
  let θ : Cardinal.{u} := ℵ₀ ⊔ #ι
  have hθ : ℵ₀ ≤ θ := le_sup_left
  have hι : #ι ≤ θ := le_sup_right
  refine ⟨b ⊔ c ⊔ D.lam0 ⊔ Order.succ θ, #(TiledRecordCode T σ ι), ?_⟩
  intro μ hμ cat X PX hX κ xs hsep
  simp only [sup_le_iff] at hμ
  have hinf : ℵ₀ ≤ μ := hθ.trans ((Order.le_succ θ).trans hμ.2)
  let δ := categoricityOrdinal μ θ
  have hδcard : δ.card = μ := categoricityOrdinal_card hinf hμ.2
  have hδlim : Order.IsSuccLimit δ := categoricityOrdinal_isSuccLimit hθ
  have hcf : θ < Ordinal.cof δ := by
    rw [categoricityOrdinal_cof hθ]
    exact Order.lt_succ θ
  obtain ⟨I, linI, nonI, e, hI⟩ := horderSmallCopy hδlim hδcard
  have dense : DenselyOrdered I := ⟨fun a b hab => by
    obtain ⟨z, ha, hb⟩ := HOrder.dense (e.symm a) (e.symm b) (e.symm.lt_iff_lt.mpr hab)
    exact ⟨e z, by simpa using e.strictMono ha, by simpa using e.strictMono hb⟩⟩
  have noMin : NoMinOrder I := ⟨fun a => by
    obtain ⟨z, hz⟩ := HOrder.noBot (e.symm a)
    exact ⟨e z, by simpa using e.strictMono hz⟩⟩
  have noMax : NoMaxOrder I := ⟨fun a => by
    obtain ⟨z, hz⟩ := HOrder.noTop (e.symm a)
    exact ⟨e z, by simpa using e.strictMono hz⟩⟩
  let d : TiledOrders T.J₀ σ := ⟨fun _ => I, fun _ => I, fun _ => linI, fun _ => linI⟩
  have hd : d.IsAt μ := ⟨fun _ => ⟨dense, noMin, noMax, hI⟩,
    fun _ => ⟨dense, noMin, noMax, hI⟩⟩
  obtain ⟨Y, PY, hY, _, ⟨pY⟩⟩ := (hT μ hμ.1.1.1 hinf).1 σ d hd
  obtain ⟨f, bij⟩ := cat X Y PX PY hX hY
  obtain ⟨g, hgf, hfg⟩ := f.exists_inverse hD hls (hX.largeVertices hμ.1.2) bij
  apply tiled_system_orbit_bound pY
    (hmaps μ μ hμ.1.1.1 hinf hμ.1.1.1 hinf) hd δ θ hδlim hθ hcf hι
    (fun _ => e) (fun _ => e)
    (fun i j => ⟨(xs i j).1, f.onVertex (xs i j).1 (xs i j).2⟩)
  intro i j hij horb
  exact hsep i j hij (horb.of_iso (hc μ hμ.1.1.2) hX hY f g hgf hfg (xs i) (xs j))

end
end AEC
