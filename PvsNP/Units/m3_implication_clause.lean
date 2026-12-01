import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_implication_clause :
    ∀ (a : assgn) (x y : var), evalClause a [(false, x), (true, y)] = true ↔ (x ∈ a → y ∈ a) := by
  intro a x y
  by_cases hx : x ∈ a <;> by_cases hy : y ∈ a <;> simp [evalClause, evalLiteral, evalVar, hx, hy]
