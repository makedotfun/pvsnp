import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.tf_fun_map_not

set_option autoImplicit false

theorem PvsNP.Units.m2_x_karp_map_not_preimage : ∀ L : Language Bool, PvsNP.KarpReducible L ({x : List Bool | x.map not ∈ L} : Language Bool) ∧
      PvsNP.KarpReducible ({x : List Bool | x.map not ∈ L} : Language Bool) L := by
  intro L
  have hflip : ∀ x : List Bool, (x.map not).map not = x := by
    intro x
    rw [List.map_map]
    have hcomp : (not ∘ not : Bool → Bool) = id := funext fun b => by cases b <;> rfl
    rw [hcomp, List.map_id]
  constructor
  · refine ⟨fun x => x.map not, PvsNP.Units.tf_fun_map_not, ?_⟩
    intro x
    show x ∈ L ↔ (x.map not).map not ∈ L
    rw [hflip x]
  · refine ⟨fun x => x.map not, PvsNP.Units.tf_fun_map_not, ?_⟩
    intro x
    show x.map not ∈ L ↔ x.map not ∈ L
    exact Iff.rfl
