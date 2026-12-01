import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_y_negative_downward :
    ∀ (N : cnf) (a b : assgn), (∀ C ∈ N, ∀ l ∈ C, l.1 = false) →
      satisfiesCnf a N → (∀ v ∈ b, v ∈ a) → satisfiesCnf b N := by
  intro N a b hneg ha hb
  unfold satisfiesCnf at ha ⊢
  rw [evalCnf_clause_iff] at ha ⊢
  intro C hC
  obtain ⟨⟨s, v⟩, hl, hl'⟩ := (evalClause_literal_iff a C).mp (ha C hC)
  have hs : s = false := hneg C hC (s, v) hl
  subst hs
  rw [evalClause_literal_iff]
  refine ⟨(false, v), hl, ?_⟩
  have hva : v ∉ a := by simpa [evalLiteral, evalVar] using hl'
  have hvb : v ∉ b := fun h => hva (hb v h)
  simp [evalLiteral, evalVar, hvb]
