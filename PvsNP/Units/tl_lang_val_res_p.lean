import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.m2_dfa_in_p

set_option autoImplicit false

namespace PvsNP.Units.tl_lang_val_res_p_aux

theorem val_cons (b : Bool) (x : List Bool) :
    Nat.ofDigits (2 : ℕ) ((b :: x).map Bool.toNat) =
      b.toNat + 2 * Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) := by
  simp [List.map_cons, Nat.ofDigits_cons]

/-- state: (value read so far, weight of the next bit), both modulo `m` -/
def δ (m : ℕ) (s : ZMod m × ZMod m) (b : Bool) : ZMod m × ZMod m :=
  (s.1 + (if b then s.2 else 0), s.2 * 2)

theorem key (m : ℕ) : ∀ (x : List Bool) (a p : ZMod m),
    x.foldl (δ m) (a, p) =
      (a + p * ((Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) : ℕ) : ZMod m), p * 2 ^ x.length) := by
  intro x
  induction x with
  | nil => intro a p; simp
  | cons b y ih =>
    intro a p
    rw [List.foldl_cons, ih, val_cons]
    cases b <;> ext <;> simp [δ, pow_succ] <;> ring

theorem mod_in_p (m r : ℕ) (hm : 0 < m) (hr : r < m) :
    ({x : List Bool | Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) % m = r} : Language Bool) ∈
      PvsNP.P := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have hset : ({x : List Bool | Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) % m = r} :
      Language Bool) =
      {x : List Bool | (fun s : ZMod m × ZMod m => decide (s.1 = (r : ZMod m)))
        (x.foldl (δ m) (0, 1)) = true} := by
    ext x
    simp only [Set.mem_setOf_eq, decide_eq_true_eq, key m x 0 1, zero_add, one_mul]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr]
  rw [hset]
  exact PvsNP.Units.m2_dfa_in_p (ZMod m × ZMod m) (δ m) (0, 1)
    (fun s => decide (s.1 = (r : ZMod m)))

end PvsNP.Units.tl_lang_val_res_p_aux

theorem PvsNP.Units.tl_lang_val_res_p :
    ({x : List Bool | Nat.ofDigits (2 : ℕ) (x.map Bool.toNat) % 5 = 2} : Language Bool) ∈
      PvsNP.P :=
  PvsNP.Units.tl_lang_val_res_p_aux.mod_in_p 5 2 (by norm_num) (by norm_num)
