import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_clause_perm_eval :
    ∀ (a : assgn) (C D : clause), C.Perm D → evalClause a C = evalClause a D := by
  intro a C D h
  rw [Bool.eq_iff_iff, evalClause_literal_iff, evalClause_literal_iff]
  constructor <;> rintro ⟨l, hl, hl'⟩
  · exact ⟨l, h.mem_iff.mp hl, hl'⟩
  · exact ⟨l, h.mem_iff.mpr hl, hl'⟩
