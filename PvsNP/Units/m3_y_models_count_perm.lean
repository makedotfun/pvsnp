import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_y_models_count_perm :
    ∀ (n : ℕ) (N M : cnf), N.Perm M →
      ((List.range n).sublists.filter (fun a => evalCnf a N)).length =
        ((List.range n).sublists.filter (fun a => evalCnf a M)).length := by
  intro n N M h
  have key : ∀ a, evalCnf a N = evalCnf a M := by
    intro a
    rw [Bool.eq_iff_iff, evalCnf_clause_iff, evalCnf_clause_iff]
    constructor
    · intro hh C hC; exact hh C (h.mem_iff.mpr hC)
    · intro hh C hC; exact hh C (h.mem_iff.mp hC)
  have hf : (fun a => evalCnf a N) = (fun a => evalCnf a M) := funext key
  rw [hf]
