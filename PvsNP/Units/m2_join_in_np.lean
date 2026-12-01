import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.fr_ladner

set_option autoImplicit false

namespace PvsNP.Units.m2_join_in_np

open PvsNP.Units.fr_ladner.PEqualNP.Library
open PvsNP.Units.fr_ladner.PEqualNP.Library.Machines
open PvsNP.Units.fr_ladner.PEqualNP.Library.Universal

private def headEq (target : Bool) : List Bool → Bool
  | [] => false
  | b :: _ => b == target

private def headD (target : Bool) : Option Bool → Bool → Option Bool × Option Bool
  | none, b => (some (b == target), none)
  | some r, _ => (some r, none)

private def headFin : Option Bool → Option Bool
  | none => some false
  | some r => some r

private theorem headD_some (target r : Bool) (l : List Bool) :
    fstRun (headD target) headFin (some r) l = [r] := by
  induction l with
  | nil => rfl
  | cons b l ih => simpa [fstRun, headD] using ih

private theorem cpt_headEq (target : Bool) :
    ComputableInPolyTime (fun x : List Bool => x) Computability.encodeBool (headEq target) := by
  refine fst_polyTime _ _ (headEq target) (headD target) headFin none ?_
  intro x
  cases x with
  | nil => rfl
  | cons b l => simpa [headEq, fstRun, headD, Computability.encodeBool] using (headD_some target (b == target) l).symm

private theorem cpt_boolNot :
    ComputableInPolyTime Computability.encodeBool Computability.encodeBool (fun b : Bool => !b) :=
  filterMap_polyTime Computability.encodeBool Computability.encodeBool (fun b => !b)
    (fun b => some (!b)) (fun b => by cases b <;> rfl)

private theorem nf_or {A B : List (Bool ⊕ Bool) → Bool}
    (hA : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) Computability.encodeBool A)
    (hB : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) Computability.encodeBool B) :
    ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) Computability.encodeBool
      (fun l => A l || B l) := by
  have h1 := cpt_comp (cpt_comp hA cpt_boolNot |> fun hA' =>
    nf_and hA' (cpt_comp hB cpt_boolNot)) cpt_boolNot
  have heq : (fun l : List (Bool ⊕ Bool) => !(!B l && !A l)) = (fun l => A l || B l) := by
    funext l
    cases A l <;> cases B l <;> rfl
  rw [← heq]
  exact h1

private theorem cpt_congr {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f f' : α → β} (h : ComputableInPolyTime ea eb f) (e : ∀ a, f a = f' a) :
    ComputableInPolyTime ea eb f' := by
  obtain rfl : f = f' := funext e
  exact h

end PvsNP.Units.m2_join_in_np

theorem PvsNP.Units.m2_join_in_np :
    ∀ L₁ L₂ : Language Bool, L₁ ∈ PvsNP.NP → L₂ ∈ PvsNP.NP →
      ({x : List Bool | (∃ y ∈ L₁, x = false :: y) ∨ (∃ y ∈ L₂, x = true :: y)} : Language Bool) ∈ PvsNP.NP := by
  intro L₁ L₂ hL₁ hL₂
  open PvsNP.Units.fr_ladner.PEqualNP.Library in
  open PvsNP.Units.fr_ladner.PEqualNP.Library.Machines in
  open PvsNP.Units.fr_ladner.PEqualNP.Library.Universal in
  obtain ⟨R₁, p₁, ⟨f₁, hf₁, cf₁⟩, hlen₁, hspec₁⟩ :=
    PvsNP.Units.fr_ladner.PEqualNP.Library.L045 L₁ ((PvsNP.Units.fr_ladner.NP_iff L₁).1 hL₁)
  obtain ⟨R₂, p₂, ⟨f₂, hf₂, cf₂⟩, hlen₂, hspec₂⟩ :=
    PvsNP.Units.fr_ladner.PEqualNP.Library.L045 L₂ ((PvsNP.Units.fr_ladner.NP_iff L₂).1 hL₂)
  let V : List Bool × List Bool → Bool := fun q =>
    (f₁ (q.1.tail, q.2) && PvsNP.Units.m2_join_in_np.headEq false q.1) ||
    (f₂ (q.1.tail, q.2) && PvsNP.Units.m2_join_in_np.headEq true q.1)
  have hfstL : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) (fun x : List Bool => x)
      (fun l => (nfDec l).1) := cpt_comp nfDec_polyTime cpt_fst
  have hsndL : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) (fun x : List Bool => x)
      (fun l => (nfDec l).2) := cpt_comp nfDec_polyTime cpt_snd
  have htailL : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) (fun x : List Bool => x)
      (fun l => (nfDec l).1.tail) := cpt_comp hfstL cpt_tail
  have hpairL : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) encodePair
      (fun l => ((nfDec l).1.tail, (nfDec l).2)) := cpt_pairG htailL hsndL
  have hB1 : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) Computability.encodeBool
      (fun l => f₁ ((nfDec l).1.tail, (nfDec l).2) && PvsNP.Units.m2_join_in_np.headEq false (nfDec l).1) :=
    nf_and (cpt_comp hfstL (PvsNP.Units.m2_join_in_np.cpt_headEq false)) (cpt_comp hpairL cf₁)
  have hB2 : ComputableInPolyTime (fun l : List (Bool ⊕ Bool) => l) Computability.encodeBool
      (fun l => f₂ ((nfDec l).1.tail, (nfDec l).2) && PvsNP.Units.m2_join_in_np.headEq true (nfDec l).1) :=
    nf_and (cpt_comp hfstL (PvsNP.Units.m2_join_in_np.cpt_headEq true)) (cpt_comp hpairL cf₂)
  have hV : ComputableInPolyTime encodePair Computability.encodeBool V :=
    PvsNP.Units.m2_join_in_np.cpt_congr (nf_restrict (PvsNP.Units.m2_join_in_np.nf_or hB1 hB2))
      (fun q => by simp [V, nfDec_encodePair])
  refine ⟨V, p₁ + p₂, hV, fun x => ?_⟩
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨w, hw⟩ := (hspec₁ y).1 hy
      have hwlen : w.length ≤ p₁.eval y.length := hlen₁ y w hw
      have hmono : p₁.eval y.length ≤ p₁.eval (false :: y).length := eval_mono p₁ (by simp)
      refine ⟨w, ?_, ?_⟩
      · simp only [Polynomial.eval_add]; omega
      · simp [V, PvsNP.Units.m2_join_in_np.headEq, (hf₁ (y, w)).1 hw]
    · obtain ⟨w, hw⟩ := (hspec₂ y).1 hy
      have hwlen : w.length ≤ p₂.eval y.length := hlen₂ y w hw
      have hmono : p₂.eval y.length ≤ p₂.eval (true :: y).length := eval_mono p₂ (by simp)
      refine ⟨w, ?_, ?_⟩
      · simp only [Polynomial.eval_add]; omega
      · simp [V, PvsNP.Units.m2_join_in_np.headEq, (hf₂ (y, w)).1 hw]
  · rintro ⟨w, -, hVw⟩
    cases x with
    | nil => simp [V, PvsNP.Units.m2_join_in_np.headEq] at hVw
    | cons b y =>
      cases b
      · simp [V, PvsNP.Units.m2_join_in_np.headEq] at hVw
        exact Or.inl ⟨y, (hspec₁ y).2 ⟨w, (hf₁ (y, w)).2 hVw⟩, rfl⟩
      · simp [V, PvsNP.Units.m2_join_in_np.headEq] at hVw
        exact Or.inr ⟨y, (hspec₂ y).2 ⟨w, (hf₂ (y, w)).2 hVw⟩, rfl⟩
