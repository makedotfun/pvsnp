import Mathlib
import PvsNP.Defs
import CookLevin

set_option autoImplicit false

theorem PvsNP.Units.m3_y_models_count_sat_iff_pos :
    ∀ (n : ℕ) (N : cnf), (∀ C ∈ N, ∀ l ∈ C, l.2 < n) →
      (SAT N ↔ 0 < ((List.range n).sublists.filter (fun a => evalCnf a N)).length) := by
  intro n N hN
  have agree : ∀ a b : assgn, (∀ C ∈ N, ∀ l ∈ C, (l.2 ∈ a ↔ l.2 ∈ b)) →
      evalCnf a N = evalCnf b N := by
    intro a b h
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
  constructor
  · rintro ⟨a, ha⟩
    have hsub : (List.range n).filter (fun v => decide (v ∈ a)) ∈ (List.range n).sublists :=
      List.mem_sublists.mpr (List.filter_sublist)
    have hev : evalCnf ((List.range n).filter (fun v => decide (v ∈ a))) N = true := by
      rw [agree _ a (fun C hC l hl => ?_)]
      · exact ha
      · have hlt := hN C hC l hl
        simp [hlt]
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hsub, hev⟩)
  · intro hpos
    obtain ⟨a, ha⟩ := List.length_pos_iff_exists_mem.mp hpos
    exact ⟨a, (List.mem_filter.mp ha).2⟩
