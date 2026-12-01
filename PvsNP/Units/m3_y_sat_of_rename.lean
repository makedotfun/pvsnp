import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

namespace PvsNP.Units.m3_y_sat_of_rename_aux

theorem eval_rename :
    ∀ (N : cnf) (f : var → var) (a : assgn),
      evalCnf a (N.map (fun C => C.map (fun l => (l.1, f l.2)))) =
        evalCnf ((N.flatten.map Prod.snd).filter (fun v => decide (f v ∈ a))) N := by
  intro N f a
  generalize ha' : (N.flatten.map Prod.snd).filter (fun v => decide (f v ∈ a)) = a'
  have hlit : ∀ C ∈ N, ∀ l ∈ C, evalLiteral a (l.1, f l.2) = evalLiteral a' l := by
    intro C hC l hl
    obtain ⟨s, v⟩ := l
    have hv : v ∈ N.flatten.map Prod.snd :=
      List.mem_map.mpr ⟨(s, v), List.mem_flatten.mpr ⟨C, hC, hl⟩, rfl⟩
    have hmem : v ∈ a' ↔ f v ∈ a := by
      rw [← ha', List.mem_filter]
      simp only [decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
    show decide (decide (f v ∈ a) = s) = decide (decide (v ∈ a') = s)
    rw [decide_eq_decide.mpr hmem.symm]
  have hcl : ∀ C ∈ N, evalClause a (C.map (fun l => (l.1, f l.2))) = evalClause a' C := by
    intro C hC
    rw [Bool.eq_iff_iff, evalClause_literal_iff, evalClause_literal_iff]
    constructor
    · rintro ⟨l', hl', h'⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      exact ⟨l, hl, by rw [← hlit C hC l hl]; exact h'⟩
    · rintro ⟨l, hl, h'⟩
      exact ⟨(l.1, f l.2), List.mem_map.mpr ⟨l, hl, rfl⟩, by rw [hlit C hC l hl]; exact h'⟩
  rw [Bool.eq_iff_iff, evalCnf_clause_iff, evalCnf_clause_iff]
  constructor
  · intro hh C hC
    rw [← hcl C hC]
    exact hh _ (List.mem_map.mpr ⟨C, hC, rfl⟩)
  · intro hh C' hC'
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    rw [hcl C hC]
    exact hh C hC

end PvsNP.Units.m3_y_sat_of_rename_aux

theorem PvsNP.Units.m3_y_sat_of_rename :
    ∀ (N : cnf) (f : var → var),
      SAT (N.map (fun C => C.map (fun l => (l.1, f l.2)))) → SAT N := by
  rintro N f ⟨b, hb⟩
  refine ⟨(N.flatten.map Prod.snd).filter (fun v => decide (f v ∈ b)), ?_⟩
  unfold satisfiesCnf at hb ⊢
  rw [← PvsNP.Units.m3_y_sat_of_rename_aux.eval_rename N f b]
  exact hb
