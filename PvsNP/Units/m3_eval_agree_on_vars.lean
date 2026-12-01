import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_eval_agree_on_vars :
    ∀ (N : cnf) (a b : assgn), (∀ C ∈ N, ∀ l ∈ C, (l.2 ∈ a ↔ l.2 ∈ b)) →
      evalCnf a N = evalCnf b N := by
  intro N a b h
  rw [Bool.eq_iff_iff, evalCnf_clause_iff, evalCnf_clause_iff]
  have hl : ∀ C ∈ N, ∀ l ∈ C, evalLiteral a l = evalLiteral b l := by
    intro C hC l hl
    obtain ⟨s, v⟩ := l
    have hv : v ∈ a ↔ v ∈ b := h C hC (s, v) hl
    show decide (decide (v ∈ a) = s) = decide (decide (v ∈ b) = s)
    rw [decide_eq_decide.mpr hv]
  have hc : ∀ C ∈ N, evalClause a C = evalClause b C := by
    intro C hC
    rw [Bool.eq_iff_iff, evalClause_literal_iff, evalClause_literal_iff]
    constructor <;> rintro ⟨l, hl', hl''⟩
    · exact ⟨l, hl', by rw [← hl C hC l hl']; exact hl''⟩
    · exact ⟨l, hl', by rw [hl C hC l hl']; exact hl''⟩
  constructor <;> intro hh C hC
  · rw [← hc C hC]; exact hh C hC
  · rw [hc C hC]; exact hh C hC
