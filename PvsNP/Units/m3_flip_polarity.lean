import Mathlib
import PvsNP.Defs
import CookLevin

namespace PvsNP.Units.m3_flip_polarity

private lemma eval_flip_iff (a a' : assgn) (p : var → Bool) (l : literal)
    (hiff : l.2 ∈ a' ↔ (if p l.2 = true then l.2 ∉ a else l.2 ∈ a)) :
    evalLiteral a' (if p l.2 then (!l.1, l.2) else l) = evalLiteral a l := by
  obtain ⟨s, v⟩ := l
  simp only [evalLiteral, evalVar] at hiff ⊢
  cases hp : p v
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hiff ⊢
    by_cases hv : v ∈ a
    · have hv' : v ∈ a' := hiff.mpr hv
      simp [hv, hv']
    · have hv' : v ∉ a' := fun h => hv (hiff.mp h)
      simp [hv, hv']
  · simp only [hp, ↓reduceIte] at hiff ⊢
    by_cases hv : v ∈ a
    · have hv' : v ∉ a' := fun h => hiff.mp h hv
      cases s <;> simp [hv, hv']
    · have hv' : v ∈ a' := hiff.mpr hv
      cases s <;> simp [hv, hv']

end PvsNP.Units.m3_flip_polarity

theorem PvsNP.Units.m3_flip_polarity :
    ∀ (N : cnf) (p : var → Bool),
      SAT (N.map (fun C => C.map (fun l => if p l.2 then (!l.1, l.2) else l))) ↔ SAT N := by
  intro N p
  constructor
  · rintro ⟨a, ha⟩
    let a' : assgn :=
      (N.flatten.map Prod.snd).filter (fun v => if p v then decide (v ∉ a) else decide (v ∈ a))
    refine ⟨a', ?_⟩
    simp only [satisfiesCnf, evalCnf, List.all_eq_true] at ha ⊢
    intro C hC
    have hC' := ha (C.map (fun l => if p l.2 then (!l.1, l.2) else l)) (List.mem_map.mpr ⟨C, hC, rfl⟩)
    simp only [evalClause, List.any_eq_true] at hC' ⊢
    obtain ⟨l', hl', hev⟩ := hC'
    obtain ⟨l, hmem, rfl⟩ := List.mem_map.mp hl'
    refine ⟨l, hmem, ?_⟩
    have hvN : l.2 ∈ N.flatten.map Prod.snd :=
      List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨C, hC, hmem⟩, rfl⟩
    have hiff : l.2 ∈ a' ↔ (if p l.2 = true then l.2 ∉ a else l.2 ∈ a) := by
      simp only [a', List.mem_filter, hvN, true_and]
      cases p l.2 <;> simp
    have heq := PvsNP.Units.m3_flip_polarity.eval_flip_iff a' a p l (by
      cases hp : p l.2 <;> simp [hp] at hiff ⊢ <;> tauto)
    rw [← heq]
    exact hev
  · rintro ⟨a, ha⟩
    let a' : assgn :=
      (N.flatten.map Prod.snd).filter (fun v => if p v then decide (v ∉ a) else decide (v ∈ a))
    refine ⟨a', ?_⟩
    simp only [satisfiesCnf, evalCnf, List.all_eq_true] at ha ⊢
    intro C' hC'
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    have hCa := ha C hC
    simp only [evalClause, List.any_eq_true] at hCa ⊢
    obtain ⟨l, hmem, hev⟩ := hCa
    refine ⟨if p l.2 then (!l.1, l.2) else l, List.mem_map.mpr ⟨l, hmem, rfl⟩, ?_⟩
    have hvN : l.2 ∈ N.flatten.map Prod.snd :=
      List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨C, hC, hmem⟩, rfl⟩
    have hiff : l.2 ∈ a' ↔ (if p l.2 = true then l.2 ∉ a else l.2 ∈ a) := by
      simp only [a', List.mem_filter, hvN, true_and]
      cases p l.2 <;> simp
    rw [PvsNP.Units.m3_flip_polarity.eval_flip_iff a a' p l hiff]
    exact hev
