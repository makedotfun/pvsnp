import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.fr_ladner

/-
Uses the settled unit PvsNP/Units/fr_ladner.lean of github.com/makedotfun/pvsnp
(Apache License 2.0): one filterMap pass writing the negated bit
(`filterMap_polyTime` with `fun b => some (!b)`). Nothing is copied; the unit
is imported.
-/

namespace PvsNP.Units.tf_fun_map_not

/-- Filtering a list with `some (!b)` is mapping `not` over it. -/
theorem filterMap_not (x : List Bool) :
    x.filterMap (fun b => some (!b)) = x.map not := by
  induction x with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem map_not_poly :
    PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString
      (fun x : List Bool => x.map not) := by
  have h : ∀ x : List Bool,
      PvsNP.encodeString (x.map not) =
        (PvsNP.encodeString x).filterMap (fun b => some (!b)) := by
    intro x
    show x.map not = x.filterMap (fun b => some (!b))
    exact (filterMap_not x).symm
  exact PvsNP.Units.fr_ladner.PEqualNP.Library.Machines.filterMap_polyTime
    PvsNP.encodeString PvsNP.encodeString (fun x : List Bool => x.map not)
    (fun b => some (!b)) h

end PvsNP.Units.tf_fun_map_not

/-- Flipping every bit of a binary string takes polynomial time (TM2). -/
theorem PvsNP.Units.tf_fun_map_not :
    PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString
      (fun x : List Bool => x.map not) :=
  PvsNP.Units.tf_fun_map_not.map_not_poly
