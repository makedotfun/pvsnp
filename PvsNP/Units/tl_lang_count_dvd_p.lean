import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_polytime_comp
import PvsNP.Units.m2_pair_build_polytime
import PvsNP.Units.m2_pair_split_polytime
import PvsNP.Units.m2_eq_polytime
import PvsNP.Units.m2_const_polytime
import PvsNP.Units.tf_fun_map_not
import PvsNP.Units.tf_fun_ones_unary
import PvsNP.Units.m2_tm_unary_divmod

namespace PvsNP.Units.tl_lang_count_dvd_p

theorem count_true_map_not (x : List Bool) : (x.map not).count true = x.count false := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    cases b <;> simp [List.count_cons, ih]

end PvsNP.Units.tl_lang_count_dvd_p

theorem PvsNP.Units.tl_lang_count_dvd_p : ({x : List Bool | x.count false ∣ x.count true} : Language Bool) ∈ PvsNP.P := by
  have hFalse : PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString
      (fun x : List Bool => List.replicate (x.count false) true) := by
    have h := PvsNP.Units.m2_polytime_comp _ _ _ _ _ PvsNP.Units.tf_fun_map_not PvsNP.Units.tf_fun_ones_unary
    convert h using 1
    funext x
    show List.replicate (x.count false) true = List.replicate ((x.map not).count true) true
    rw [PvsNP.Units.tl_lang_count_dvd_p.count_true_map_not]
  have hMod : PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString
      (fun x : List Bool => List.replicate (x.count true % x.count false) true) := by
    have h := PvsNP.Units.m2_polytime_comp _ _ _ _ _ (PvsNP.Units.m2_pair_build_polytime _ _ PvsNP.Units.tf_fun_ones_unary hFalse) PvsNP.Units.m2_tm_unary_divmod.2
    convert h using 1
    funext x
    simp
  have hEq : PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeAnswer
      (fun x : List Bool => decide (List.replicate (x.count true % x.count false) true = [])) :=
    PvsNP.Units.m2_polytime_comp _ _ _ _ _ (PvsNP.Units.m2_pair_build_polytime _ _ hMod (PvsNP.Units.m2_const_polytime [])) PvsNP.Units.m2_eq_polytime
  refine ⟨fun x => decide (List.replicate (x.count true % x.count false) true = []), hEq, ?_⟩
  intro x
  simp only [Set.mem_setOf_eq]
  show (x.count false ∣ x.count true) ↔ decide (List.replicate (x.count true % x.count false) true = []) = true
  rw [Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h
    simp [h]
  · intro h
    simp only [decide_eq_true_eq] at h
    have hlen := congrArg List.length h
    simp at hlen
    exact hlen
