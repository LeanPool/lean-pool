/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RTrop
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Cash.NSA
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.XTrop.Tactic

/-! # Grids for hyperreal integers, standard reals and residues -/

namespace OAI.NumberTheory.RankCircuits.NSA

namespace XRTrop

open Tropic Tropic.X

@[expose] public section
noncomputable section

/-- The `Kit` on the hyperreal numbers. -/
abbrev k : Kit := ⟨ℝˢ⟩

/-- The discrete grid of hyperintegers. -/
def discrete : Grid k :=
  Grid.lattice k (hintCastHom ℝ).range (by
    rintro _ ⟨n,rfl⟩
    change (0 < (n:ℝˢ) → 1 ≤ (n:ℝˢ)) ∧ ((n:ℝˢ) < 0 → (n:ℝˢ) ≤ -1)
    standardize
    exact Grid.ints ⟨ℝ⟩ n)

/-- The scalar grid of standard real numbers. -/
def arch : Grid k :=
  Grid.field k (stdRingHom ℝ).fieldRange 2 (by
    rintro _ ⟨x,rfl⟩
    exact grow_std x)

/-- The scalar grid given by the coefficient field of the scale `s`. -/
def residue (s : Scale) : Grid k :=
  Grid.field k s.coefficient s.v (fun _ h => Scale.mod_mem h)

theorem hInt (n : ℤˢ) : G.Mem k discrete (n:ℝˢ) := ⟨n,rfl⟩
theorem hnat (n : ℕˢ) : G.Mem k discrete (n:ℝˢ) :=
  ⟨(n:ℤˢ),hintCast_hnatCast n⟩
theorem standard (x : ℝ) : G.Mem k arch (std x) := ⟨x,rfl⟩
theorem val (s : Scale) (x : s.R) : G.Mem k (residue s) x.val := x.property
theorem up (s : Scale) : ∀ x, G.Mem k arch x → G.Mem k (residue s) x := by
  rintro _ ⟨x,rfl⟩
  exact s.std_mem x

/-- The cast from hyperintegers to hyperreals. -/
abbrev int : ℤˢ → ℝˢ := hintCast
/-- The cast from hypernaturals to hyperreals. -/
abbrev nat : ℕˢ → ℝˢ := hnatCast
/-- The standard embedding of the reals into the hyperreals. -/
abbrev embed : ℝ → ℝˢ := std

end
end

meta section
open Lean Meta

private def seed (e : Expr) : MetaM (Label.Seed Expr) :=
  withReducibleAndInstances do
    if e.isAppOfArity ``Scale.R.val 2 then
      let s := e.getArg! 0
      let ext : Label.Extension Expr :=
        ⟨mkApp (mkConst ``residue) s, mkApp (mkConst ``up) s, mkApp (mkConst ``Scale.v) s⟩
      return { scalar := some (some ext, mkApp2 (mkConst ``val) s e.appArg!) }
    if e.isAppOf ``hnatCast && e.isApp then
      if ← isDefEq e.appFn! (mkConst ``nat) then
        return { discrete := some (mkApp (mkConst ``hnat) e.appArg!) }
    if e.isAppOf ``hintCast && e.isApp then
      if ← isDefEq e.appFn! (mkConst ``int) then
        return { discrete := some (mkApp (mkConst ``hInt) e.appArg!) }
    if e.isAppOf ``std && e.isApp then
      if ← isDefEq e.appFn! (mkConst ``embed) then
        return { scalar := some (none, mkApp (mkConst ``standard) e.appArg!) }
    return {}

/-- Requires ambient kit defeq canonical hyperreals. -/
public def hook : Hook where
  toHook := RTrop.hook
  setup _ := ⟨mkConst ``discrete,mkConst ``arch⟩
  seed := seed

end
end XRTrop

open Lean Elab Tactic

public meta section

/-- Residue variant of `xtrop`, like `rtrop`. -/
scoped syntax (name := xrtropTac) &"xrtrop" Lean.Parser.Tactic.optConfig
  (ppSpace &"only")? (" [" term,* "]")?
  (colGt " unfold" " [" ident,* "]")? : tactic

/-- Elaborates the `xrtrop` tactic by running `xtrop` over `Hy Real` with the hyperreal hook. -/
@[tactic xrtropTac] def evalXRTrop : Tactic := fun stx => do
  let `(tactic| xrtrop $cfg:optConfig $[only%$onlyTk]? $[[$args,*]]? $[unfold [$ds,*]]?) := stx
    | throwUnsupportedSyntax
  Tropic.X.evalXTropWith XRTrop.hook
    (← `(tactic| xtrop $cfg:optConfig over (Hy Real)
          $[only%$onlyTk]? $[[$args,*]]? $[unfold [$ds,*]]?))

end
end OAI.NumberTheory.RankCircuits.NSA
