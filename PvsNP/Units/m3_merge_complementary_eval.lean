import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_merge_complementary_eval :
    ∀ (a : assgn) (l : literal) (C : clause),
      evalCnf a [l :: C, (!l.1, l.2) :: C] = evalClause a C := by
  intro a l C
  obtain ⟨s, v⟩ := l
  by_cases hv : v ∈ a <;> cases s <;> simp [evalCnf, evalClause, evalLiteral, evalVar, hv]
