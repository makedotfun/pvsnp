import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_dfa_in_p
import PvsNP.Units.tl_lang_count_mod_all_p
import PvsNP.Units.tl_lang_prefix_all_p

set_option autoImplicit false

namespace PvsNP.Units.m2_tm_y_count_mod_test_aux

theorem decider_of_P {L : Language Bool} (hL : L ∈ PvsNP.P) (p : List Bool → Bool)
    (hp : ∀ x, x ∈ L ↔ p x = true) :
    PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeAnswer p := by
  obtain ⟨f, hf, hiff⟩ := hL
  have hfp : f = p := funext fun x => Bool.eq_iff_iff.mpr ((hiff x).symm.trans (hp x))
  rw [← hfp]
  exact hf

end PvsNP.Units.m2_tm_y_count_mod_test_aux

theorem PvsNP.Units.m2_tm_y_count_mod_test :
    ∀ k r : ℕ, PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeAnswer
      (fun x : List Bool => decide (x.count true % k = r)) := by
  intro k r
  exact PvsNP.Units.m2_tm_y_count_mod_test_aux.decider_of_P
    (PvsNP.Units.tl_lang_count_mod_all_p k r)
    (fun x : List Bool => decide (x.count true % k = r)) (fun x => (decide_eq_true_iff (p := x.count true % k = r)).symm)
