/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Spot
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Batch
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C10.Slots.Lens
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
# Pixels

A pixel realizes one sample of one word (deterministic quadrature
cell). It has both anchors per slot. For replay we will need to
act both from the original geometry and the intermediate one with
just the added V anchors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR Cfg

variable {κ : Type} {U : Ultrafilter κ}
    {W V D : Coh} [W.Here] [V.Strict] {G : QGroup}
    {F : W.Strong V} {L : Joint U V D} {ρ : CoreAction W G}
    {s : Kit} {Φ : s.N.Map D.G} [Φ.PP] [Φ.Sym]
    {ext : Φ.Link → Pack F L} {N : Rig F L ρ}
    {Ω : Samples}

variable {g : SiteGeo Ω} {t : Telescope g} {C : Type} [Fintype C]

/-- The word geometry of `g` on the whole slot set `C`. -/
abbrev Geo.allWord (g : SiteGeo Ω) (C : Type) [Fintype C] :
    Geo (Ω.power C) (fun i : C => i) := g.word (.refl C)

/-- The pins of the telescope gazer repeated over `C`. -/
abbrev Telescope.pins (t : Telescope g) (C : Type) [Fintype C] :
    Pins (C × t.gazer.I) := t.gazer.P.repeat C

open scoped Classical in
/-- Light up the word. -/
def glow (d : Ctx (t.pins C)) (c : C → Cfg G κ) (i : d.I) : Cfg G κ :=
  Function.extend d.incl.anc (fun (j,u) => flash t.v t.h (c j) u) 0 i

/-- A pixel: a sample point for each slot with a context, link, arrow, and object and pack per
configuration. -/
structure Pixel (G : QGroup) (F : W.Strong V) (L : Joint U V D)
    (Φ : s.N.Map D.G) (t : Telescope g) (C : Type) [Fintype C] where
  /-- The sample point of each slot. -/
  sample : C → Ω
  /-- The context on the telescope pins. -/
  d : Ctx (t.pins C)
  /-- The link of the pixel. -/
  e : Φ.Link
  /-- The arrow of the pixel. -/
  f : s.N.Arr
  /-- The object of `D.C` for each configuration. -/
  obj : (C → Cfg G κ) → D.C.Ob
  /-- The pack for each configuration. -/
  pack : (C → Cfg G κ) → Pack F L

/-- The stage on the word geometry with coefficient `Y` and rank `r`. -/
abbrev siteStage (g : SiteGeo Ω) (C : Type) [Fintype C] (Y : s.N.Ob)
    (r : ℝ) (hr : 0 < r) :
    Stage s (Ω.power C) (fun i : C => i) :=
  ⟨g.allWord C, Y, r, hr⟩

namespace Pixel

variable (b : Pixel G F L Φ t C)

/-- The cut delivered by a term through the pixel's restricted context along its link and arrow. -/
def yield (y : Φ.Link) : Term s (g.P.repeat C) y.src → D.G.Cut :=
  (b.d.restrict (t.step.pe.repeat C)).deliver b.e y b.f

/-- The degree function of the pixel object tensored with the external target. -/
def δ (ext : Φ.Link → Pack F L) (y : Φ.Link) (c : C → Cfg G κ) :=
  D.D (b.obj c * (ext y).tgt)

/-- The rank of the source of the pixel link times `r`. -/
def mass (r : ℝ) := b.e.src.rk * r

/-- The property that the pixel context weighs its sample covariance and is a lens shot in every
configuration. -/
structure Lit (lens : Lens ext N) : Prop where
  weighs : b.d.Weighs ((t.gazer.allWord C).cov 0 b.sample)
  glow (c) : lens.Shot b.d.toDesk (glow b.d c) b.e b.f (b.obj c) (b.pack c)

end Pixel

namespace Lens

/-- Pixel consequences and replay ticket with arbitrary exterior y. -/
structure Films (lens : Lens ext N) (t : Telescope g) (C : Type) [Fintype C]
    (y : Φ.Link) (r : ℝ) (hr : 0 < r) : Prop where
  host {b : Pixel G F L Φ t C} : b.Lit lens → ∀ T,
    b.yield y T ≤ (b.e.tgt * y.tgt).full
  len {b : Pixel G F L Φ t C} : b.Lit lens → ∀ T,
    len (b.yield y T) = b.mass r * (siteStage g C y.src r hr).runρ T b.sample
  pressure {b : Pixel G F L Φ t C}
      {ι : Type} [Fintype ι] {p : Pens ι (Term s (g.P.repeat C) y.src)} :
    b.Lit lens → p.Nonneg → ∀ c w,
      (b.δ ext y c).P (p.map (b.yield y)) w =
        b.mass r * (siteStage g C y.src r hr).runW (probe U c) p w b.sample
  price {b : Pixel G F L Φ t C} {x : QCol C} {T a} :
    b.Lit lens → (siteStage g C y.src r hr).hit x T b.sample a →
      (b.pack (allH x) * ext y).Price (b.yield y T) (b.mass r * a)
  ticket (x : QCol C) {ι : Type} [Fintype ι]
      {p : Pens ι (Term s (g.P.repeat C) y.src)} {w m : ℝ} :
    p.Nonneg → 0 < m → m < w →
    ∃ R, ∃ e : (siteStage g C y.src r hr).Ext R, ∃ T : R.Tpl,
      ∀ {b : Pixel G F L Φ t C}, b.Lit lens → ∀ q, q ≤ (b.e.src * y.src).full →
        dueReplay (b.δ ext y (allH x)) (b.δ ext y (allV x))
          (p.map (b.yield y)) w m ((b.e*y).cut q) ≤
          b.mass r * R.runPay x (p.map e.lift) w m T b.sample

end Lens

end OAI.NumberTheory.BSD.RADCOM.C10
