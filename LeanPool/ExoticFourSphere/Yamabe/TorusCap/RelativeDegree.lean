/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Lie.Product
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.InteriorProblem
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.LiePullback
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.ActionOperations
public import LeanPool.ExoticFourSphere.Yamabe.Degree.AbsoluteCount

/-!
# Torus Cap: Relative Degree
-/

namespace ExoticFourSphere

public section
@[expose] section
noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Gauge Analysis.Hilbert Yamabe.Manifolds

variable {p : BoundaryAction}

namespace InteriorProblem
variable (i : InteriorProblem p) (w : BoundarySubgroup p)

/-- Pullback gauge group for interior with this boundary subgroup. -/
abbrev Group := LiePullback i.gaugeTrace w.traceHom
/-- Abbreviation for `LiePullback.fstG _ _`. -/
abbrev gi : i.Group w →G i.GaugeGroup := LiePullback.fstG _ _
/-- Abbreviation for `LiePullback.sndG _ _`. -/
abbrev gw : i.Group w →G w.GroupType := LiePullback.sndG _ _

/-- Abbreviation for `i.action.pull (i.gi w)`. -/
abbrev constrainedAction : AffineAction (i.Group w) i.Configurations := i.action.pull (i.gi w)

variable {w} (r : BoundaryTarget w)

/--
The constrained representation is
`(i.representation.pull (i.gi w)).prod (r.representation.pull (i.gw w))`.
-/
abbrev constrainedRepresentation : SmoothRepresentation (i.Group w) (i.EquationSpace × r.Target) :=
  (i.representation.pull (i.gi w)).prod (r.representation.pull (i.gw w))

end InteriorProblem
variable {p' : BoundaryAction}

/-- The product of the boundary data and their group actions. -/
abbrev BoundaryAction.prod (p p' : BoundaryAction) : BoundaryAction where
  GaugeGroup := p.GaugeGroup × p'.GaugeGroup
  TraceSpace := p.TraceSpace × p'.TraceSpace
  action := p.action.external p'.action

/-- Take the product of two interior problems and their boundary data. -/
abbrev InteriorProblem.prod (i : InteriorProblem p) (j : InteriorProblem p') : InteriorProblem
    (p.prod p') where
  GaugeGroup := i.GaugeGroup × j.GaugeGroup
  Configurations := i.Configurations × j.Configurations
  EquationSpace := i.EquationSpace × j.EquationSpace
  action := i.action.external j.action
  representation := i.representation.external j.representation
  gaugeTrace := i.gaugeTrace.prodMap j.gaugeTrace
  traceMap := Prod.map i.traceMap j.traceMap
  equation := Prod.map i.equation j.equation

/-- Product given by `m.Space × m'.Space traceMap := m.traceMap.prodMap m'.traceMap`. -/
abbrev IncomingSpace.prod (m : IncomingSpace p) (m' : IncomingSpace p') : IncomingSpace
    (p.prod p') where
  Space := m.Space × m'.Space
  traceMap := m.traceMap.prodMap m'.traceMap

/-- Abbreviation for `w.GroupType traceHom := w.traceHom.prod w.traceHom`. -/
abbrev BoundarySubgroup.diag (w : BoundarySubgroup p) : BoundarySubgroup (p.prod p) where
  GroupType := w.GroupType
  traceHom := w.traceHom.prod w.traceHom

/--
Abbreviation for
`r.Target × s.Target representation := r.representation.prod s.representation`.
-/
abbrev BoundaryTarget.diagProd {w : BoundarySubgroup p} (r s : BoundaryTarget w) :
    BoundaryTarget w.diag where
  Target := r.Target × s.Target
  representation := r.representation.prod s.representation

end Yamabe.TorusCap

end
end
end
end ExoticFourSphere

namespace ExoticFourSphere

public section
@[expose] section
noncomputable section
namespace Yamabe.TorusCap
open Yamabe.Gauge Analysis.Hilbert Yamabe.Manifolds

variable {p : BoundaryAction} {w : BoundarySubgroup p}

/-- The condition `∀ t, ((fderiv ℝ row t) ∘L m.traceMap).IsFredholm`. -/
def IncomingSpace.Admissible (m : IncomingSpace p) {D : Type} [NormedAddCommGroup D]
    [NormedSpace ℝ D] (row : p.TraceSpace → D) :=
  ∀ t, ((fderiv ℝ row t) ∘L m.traceMap).IsFredholm

namespace InteriorProblem
variable (i : InteriorProblem p)

/-- The boundary equation with the given row has a Fredholm linearization. -/
abbrev Fredholm (r : BoundaryTarget w) (row : p.TraceSpace → r.Target) :=
  ∃ n, Yamabe.Degree.FredholmEquation (i.constrainedAction w) (i.constrainedRepresentation r)
    (i.equationWithTrace row) n

/-- Interior problem Fredholm property with respect to an incoming space. -/
def Elliptic (m : IncomingSpace p) :=
  ∀ {w : BoundarySubgroup p} (r : BoundaryTarget w) (row : p.TraceSpace → r.Target), r.Valid row
    → m.Admissible row →
    i.Fredholm r row

/-- Absolute degree of an isolated free compact zero set K with this row.
None when index is nonzero or the raw gauge-determinant is nonorientable.
-/
abbrev deg? (r : BoundaryTarget w) (row : p.TraceSpace → r.Target) (K : Set i.Configurations) :
    Option ℕ :=
  Yamabe.Degree.absDegree? (i.constrainedAction w) (i.constrainedRepresentation r)
    (i.equationWithTrace row) K

/-- The boundary group element preserves the relevant orientation. -/
abbrev Positive (r : BoundaryTarget w) (row : p.TraceSpace → r.Target) (g : i.Group w) :=
  Yamabe.Degree.PreservesOrientation (i.constrainedAction w) (i.constrainedRepresentation r)
    (i.equationWithTrace row) g

/-- Abbreviation for `Yamabe.Degree.zeros (i.equationWithTrace row) U`. -/
abbrev sol {D : Type} [NormedAddCommGroup D]
    (row : p.TraceSpace → D) (U : Set i.Configurations) : Set i.Configurations :=
  Yamabe.Degree.zeros (i.equationWithTrace row) U

/-- Abbreviation for `i.deg? r row (i.sol row U)`. -/
abbrev count? (r : BoundaryTarget w) (row : p.TraceSpace → r.Target)
    (U : Set i.Configurations) : Option ℕ :=
  i.deg? r row (i.sol row U)

/--
Abbreviation for
`Yamabe.Degree.IsolatedLocus (i.constrainedAction w) (i.equationWithTrace row) (i.sol row U)`.
-/
abbrev IsIsolatedSolutionLocus (w : BoundarySubgroup p) {D : Type} [NormedAddCommGroup D]
 (row : p.TraceSpace → D) (U : Set i.Configurations) :=
  Yamabe.Degree.IsolatedLocus (i.constrainedAction w) (i.equationWithTrace row) (i.sol row U)

end InteriorProblem
end Yamabe.TorusCap

end

end

end

end ExoticFourSphere
