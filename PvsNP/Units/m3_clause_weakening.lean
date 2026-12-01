import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_clause_weakening :
    ∀ (a : assgn) (C D : clause), (∀ l ∈ C, l ∈ D) → evalClause a C = true → evalClause a D = true := by
  intro a C D h hC
  obtain ⟨l, hl, hl'⟩ := (evalClause_literal_iff a C).mp hC
  exact (evalClause_literal_iff a D).mpr ⟨l, h l hl, hl'⟩
