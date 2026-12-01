import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_join_in_np
import PvsNP.Units.m2_conp_join

set_option autoImplicit false

theorem PvsNP.Units.m2_np_conp_join :
    ∀ L₁ L₂ : Language Bool, L₁ ∈ PvsNP.NP ∩ PvsNP.coNP → L₂ ∈ PvsNP.NP ∩ PvsNP.coNP →
      ({x : List Bool | (∃ y ∈ L₁, x = false :: y) ∨ (∃ y ∈ L₂, x = true :: y)} : Language Bool) ∈ PvsNP.NP ∩ PvsNP.coNP := by
  intro L₁ L₂ h₁ h₂
  constructor
  · exact PvsNP.Units.m2_join_in_np L₁ L₂ h₁.1 h₂.1
  · exact PvsNP.Units.m2_conp_join L₁ L₂ h₁.2 h₂.2
