import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_y_eval_shift :
    ∀ (N : cnf) (a : assgn) (k : ℕ),
      evalCnf (a.map (fun v => v + k)) (N.map (fun C => C.map (fun l => (l.1, l.2 + k)))) =
        evalCnf a N := by
  intro N a k
  have hlit : ∀ l : literal,
      evalLiteral (a.map (fun v => v + k)) (l.1, l.2 + k) = evalLiteral a l := by
    intro l
    obtain ⟨s, v⟩ := l
    have hmem : v + k ∈ a.map (fun v => v + k) ↔ v ∈ a := by simp
    show decide (decide (v + k ∈ a.map (fun v => v + k)) = s) = decide (decide (v ∈ a) = s)
    rw [decide_eq_decide.mpr hmem]
  have hcl : ∀ C : clause, evalClause (a.map (fun v => v + k))
      (C.map (fun l => (l.1, l.2 + k))) = evalClause a C := by
    intro C
    rw [Bool.eq_iff_iff, evalClause_literal_iff, evalClause_literal_iff]
    constructor
    · rintro ⟨l', hl', h'⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      exact ⟨l, hl, by rw [← hlit l]; exact h'⟩
    · rintro ⟨l, hl, h'⟩
      exact ⟨(l.1, l.2 + k), List.mem_map.mpr ⟨l, hl, rfl⟩, by rw [hlit l]; exact h'⟩
  rw [Bool.eq_iff_iff, evalCnf_clause_iff, evalCnf_clause_iff]
  constructor
  · intro hh C hC
    rw [← hcl C]
    exact hh _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
  · intro hh C' hC'
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    rw [hcl C]
    exact hh C hC
