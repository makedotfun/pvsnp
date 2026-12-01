import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_y_models_count_conj_le :
    ∀ (n : ℕ) (N M : cnf),
      ((List.range n).sublists.filter (fun a => evalCnf a (N ++ M))).length ≤
        ((List.range n).sublists.filter (fun a => evalCnf a N)).length := by
  intro n N M
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  exact List.countP_mono_left (fun a _ h => ((evalCnf_app_iff a N M).mp h).1)
