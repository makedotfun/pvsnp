import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_eval_fresh_var :
    ∀ (N : cnf) (a : assgn) (v : var), (∀ C ∈ N, ∀ l ∈ C, l.2 ≠ v) →
      evalCnf (v :: a) N = evalCnf a N := by
  intro N a v h
  rw [Bool.eq_iff_iff, evalCnf_clause_iff, evalCnf_clause_iff]
  have hl : ∀ C ∈ N, ∀ l ∈ C, evalLiteral (v :: a) l = evalLiteral a l := by
    intro C hC l hl
    obtain ⟨s, w⟩ := l
    have hw : w ≠ v := h C hC (s, w) hl
    show decide (decide (w ∈ v :: a) = s) = decide (decide (w ∈ a) = s)
    by_cases hwa : w ∈ a <;> simp [hw, hwa]
  have hc : ∀ C ∈ N, evalClause (v :: a) C = evalClause a C := by
    intro C hC
    rw [Bool.eq_iff_iff, evalClause_literal_iff, evalClause_literal_iff]
    constructor <;> rintro ⟨l, hl', hl''⟩
    · exact ⟨l, hl', by rw [← hl C hC l hl']; exact hl''⟩
    · exact ⟨l, hl', by rw [hl C hC l hl']; exact hl''⟩
  constructor <;> intro hh C hC
  · rw [← hc C hC]; exact hh C hC
  · rw [hc C hC]; exact hh C hC
