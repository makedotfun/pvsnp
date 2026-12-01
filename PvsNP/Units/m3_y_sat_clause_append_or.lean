import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_y_sat_clause_append_or :
    ∀ (N : cnf) (C D : clause), SAT ((C ++ D) :: N) ↔ SAT (C :: N) ∨ SAT (D :: N) := by
  intro N C D
  constructor
  · rintro ⟨a, ha⟩
    unfold satisfiesCnf at ha
    rw [evalCnf_clause_iff] at ha
    obtain ⟨l, hl, hl'⟩ := (evalClause_literal_iff a _).mp (ha (C ++ D) (by simp))
    rcases List.mem_append.mp hl with h | h
    · left
      refine ⟨a, ?_⟩
      unfold satisfiesCnf
      rw [evalCnf_clause_iff]
      intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact (evalClause_literal_iff a _).mpr ⟨l, h, hl'⟩
      · exact ha E (List.mem_cons_of_mem _ hE)
    · right
      refine ⟨a, ?_⟩
      unfold satisfiesCnf
      rw [evalCnf_clause_iff]
      intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact (evalClause_literal_iff a _).mpr ⟨l, h, hl'⟩
      · exact ha E (List.mem_cons_of_mem _ hE)
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · refine ⟨a, ?_⟩
      unfold satisfiesCnf at ha ⊢
      rw [evalCnf_clause_iff] at ha ⊢
      intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · obtain ⟨l, hl, hl'⟩ := (evalClause_literal_iff a C).mp (ha C (by simp))
        exact (evalClause_literal_iff a _).mpr ⟨l, List.mem_append_left _ hl, hl'⟩
      · exact ha E (List.mem_cons_of_mem _ hE)
    · refine ⟨a, ?_⟩
      unfold satisfiesCnf at ha ⊢
      rw [evalCnf_clause_iff] at ha ⊢
      intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · obtain ⟨l, hl, hl'⟩ := (evalClause_literal_iff a D).mp (ha D (by simp))
        exact (evalClause_literal_iff a _).mpr ⟨l, List.mem_append_right _ hl, hl'⟩
      · exact ha E (List.mem_cons_of_mem _ hE)
