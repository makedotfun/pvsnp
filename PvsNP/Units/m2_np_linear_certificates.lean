import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.fr_ladner
import PvsNP.Units.m2_unary_pad_np

set_option autoImplicit false

namespace PvsNP.Units.m2_np_linear_certificates

open PvsNP.Units.fr_ladner.PEqualNP.Library
open PvsNP.Units.fr_ladner.PEqualNP.Library.Machines
open PvsNP.Units.fr_ladner.PEqualNP.Library.Universal
open PvsNP.Units.m2_unary_pad_np

private theorem cpt_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

private theorem cpt_pad (p : Polynomial ℕ) :
    PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodeString
      (fun x : List Bool => List.replicate (p.eval x.length) true ++ false :: x) := by
  have h1 : CPT (fun x : List Bool => List.replicate (p.eval x.length) true) := L055 p
  have h2 : CPT (fun x : List Bool => [false] ++ x) := cpt_app2 (cpt_const [false]) cpt_id
  have h3 : CPT (fun x : List Bool => List.replicate (p.eval x.length) true ++ ([false] ++ x)) :=
    cpt_app2 h1 h2
  exact cpt_eq h3 (fun x => by simp)

private theorem main_proof :
    ∀ L ∈ PvsNP.NP, ∃ L' : Language Bool, PvsNP.KarpReducible L L' ∧
      ∃ V : List Bool × List Bool → Bool, PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeAnswer V ∧
        ∀ y : List Bool, y ∈ L' ↔ ∃ w : List Bool, w.length ≤ y.length ∧ V (y, w) = true := by
  rintro L ⟨V, p, hV, hspec⟩
  let L' : Language Bool :=
    {y : List Bool | ∃ (t : ℕ) (x w : List Bool),
      y = List.replicate t true ++ false :: x ∧ w.length ≤ t ∧ V (x, w) = true}
  refine ⟨L', ?_, upV V, cpt_upV hV, fun y => ?_⟩
  · refine ⟨fun x => List.replicate (p.eval x.length) true ++ false :: x, cpt_pad p, fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨w, hwl, hVw⟩ := (hspec x).mp hx
      exact ⟨p.eval x.length, x, w, rfl, hwl, hVw⟩
    · rintro ⟨t, x', w, heq, hwt, hVw⟩
      have hhd : hd (List.replicate (p.eval x.length) true ++ false :: x) =
          hd (List.replicate t true ++ false :: x') := congrArg hd heq
      have h1 : hd (List.replicate (p.eval x.length) true ++ false :: x) = un (p.eval x.length) :=
        hd_un (p.eval x.length) x
      have h2 : hd (List.replicate t true ++ false :: x') = un t := hd_un t x'
      rw [h1, h2] at hhd
      have ht : p.eval x.length = t := by
        have hl := congrArg List.length hhd
        simpa [un_length] using hl
      have hdrop : dropN (List.replicate (p.eval x.length) true ++ false :: x) =
          dropN (List.replicate t true ++ false :: x') := congrArg dropN heq
      have h3 : dropN (List.replicate (p.eval x.length) true ++ false :: x) = x :=
        dropN_un (p.eval x.length) x
      have h4 : dropN (List.replicate t true ++ false :: x') = x' := dropN_un t x'
      rw [h3, h4] at hdrop
      subst hdrop
      rw [← ht] at hwt
      exact (hspec x).mpr ⟨w, hwt, hVw⟩
  · constructor
    · rintro ⟨t, x, w, rfl, hwt, hxw⟩
      refine ⟨w, ?_, ?_⟩
      · simp only [List.length_append, List.length_replicate, List.length_cons]
        omega
      · have h1 : hd (List.replicate t true ++ false :: x) = un t := hd_un t x
        have h2 : dropN (List.replicate t true ++ false :: x) = x := dropN_un t x
        have h3 : upPadA (List.replicate t true ++ false :: x) = x ++ [false] := by
          have e : (List.replicate t true ++ false :: x) ++ [false] =
              un t ++ false :: (x ++ [false]) := by simp [un]
          rw [upPadA, e, dropN_un]
        show upV V (List.replicate t true ++ false :: x, w) = true
        simp only [upV, h1, h2, h3, un_length]
        simp [hwt, hxw]
    · rintro ⟨w, -, hVy⟩
      have hV' : upV V (y, w) = true := hVy
      simp only [upV, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hV'
      obtain ⟨hA, hlen, hf⟩ := hV'
      have hA' : upPadA y ≠ [] := by
        intro h
        rw [h] at hA
        simp at hA
      have hs := (up_hd_split y).resolve_left hA'
      refine ⟨(hd y).length, dropN y, w, ?_, hlen, hf⟩
      have hu : hd y = List.replicate (hd y).length true := up_hd_eq_un y
      rw [← hu]
      exact hs

end PvsNP.Units.m2_np_linear_certificates

theorem PvsNP.Units.m2_np_linear_certificates :
    ∀ L ∈ PvsNP.NP, ∃ L' : Language Bool, PvsNP.KarpReducible L L' ∧
      ∃ V : List Bool × List Bool → Bool, PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeAnswer V ∧
        ∀ y : List Bool, y ∈ L' ↔ ∃ w : List Bool, w.length ≤ y.length ∧ V (y, w) = true :=
  PvsNP.Units.m2_np_linear_certificates.main_proof
