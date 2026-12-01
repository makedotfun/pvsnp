import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_sat_perm :
    ∀ N M : cnf, N.Perm M → (SAT N ↔ SAT M) := by
  intro N M h
  have key : ∀ a, evalCnf a N = evalCnf a M := by
    intro a
    rw [Bool.eq_iff_iff, evalCnf_clause_iff, evalCnf_clause_iff]
    constructor
    · intro hh C hC; exact hh C (h.mem_iff.mpr hC)
    · intro hh C hC; exact hh C (h.mem_iff.mp hC)
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (key a).symm.trans ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, (key a).trans ha⟩
