import Mathlib
import PvsNP.Defs
import CookLevin
import PvsNP.Units.fr_ladner

set_option autoImplicit false

namespace PvsNP.Units.m2_tm_ab_pair_codec_aux

open PvsNP.Units.fr_ladner.PEqualNP.Library
open PvsNP.Units.fr_ladner.PEqualNP.Library.Machines
open PvsNP.Units.fr_ladner.PEqualNP.Library.Universal

private abbrev CPT (f : List Bool → List Bool) : Prop :=
  ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f

private abbrev LPair := PvsNP.Units.fr_ladner.PEqualNP.Library.encodePair

private theorem lpair_eq : LPair = PvsNP.encodePair := by
  funext ⟨a, b⟩
  simp [LPair, PvsNP.Units.fr_ladner.PEqualNP.Library.encodePair, PvsNP.encodePair,
    Computability.encodingProd, Computability.encodingList]

private def dblD (_ : Unit) (b : Bool) : Unit × Option Bool × Option Bool :=
  ((), some b, some b)

private theorem dblD_run (l : List Bool) :
    fstRun2 dblD (fun _ => none) () l = l.flatMap (fun b => [b, b]) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [fstRun2, dblD, Option.toList_some, List.singleton_append, List.flatMap_cons,
      List.cons_append, List.nil_append, ih]

private theorem cpt_dbl : CPT (fun l : List Bool => l.flatMap (fun b => [b, b])) :=
  fst2_polyTime _ _ _ dblD (fun _ => none) () (fun l => (dblD_run l).symm)

private theorem cpt_enc :
    PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeString
      (fun p : List Bool × List Bool =>
        p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])) := by
  have h1 : CPT (fun s : List Bool => (unpairB s).1.flatMap (fun b => [b, b])) :=
    cpt_comp (g := fun l : List Bool => l.flatMap (fun b => [b, b])) cpt_unpairB1 cpt_dbl
  have h2 : CPT (fun s : List Bool => (unpairB s).2.flatMap (fun b => [b, b])) :=
    cpt_comp (g := fun l : List Bool => l.flatMap (fun b => [b, b])) cpt_unpairB2 cpt_dbl
  have hstr : CPT (fun s : List Bool =>
      (unpairB s).1.flatMap (fun b => [b, b]) ++ [false, true] ++
        (unpairB s).2.flatMap (fun b => [b, b])) :=
    cpt_app2 (cpt_app2 h1 (cpt_const [false, true])) h2
  have hpair : ComputableInPolyTime PvsNP.encodePair (fun x : List Bool => x)
      (fun p : List Bool × List Bool => pairB p.1 p.2) := by
    rw [← lpair_eq]
    exact cpt_pairB
  have hcomp := cpt_comp (ea := PvsNP.encodePair) (eb := fun x : List Bool => x)
    (ec := fun x : List Bool => x)
    (f := fun p : List Bool × List Bool => pairB p.1 p.2)
    (g := fun s : List Bool =>
      (unpairB s).1.flatMap (fun b => [b, b]) ++ [false, true] ++
        (unpairB s).2.flatMap (fun b => [b, b]))
    hpair hstr
  have heq : (fun p : List Bool × List Bool =>
      (unpairB (pairB p.1 p.2)).1.flatMap (fun b => [b, b]) ++ [false, true] ++
        (unpairB (pairB p.1 p.2)).2.flatMap (fun b => [b, b])) =
      (fun p : List Bool × List Bool =>
        p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])) := by
    funext ⟨x, y⟩
    simp [unpairB_pairB]
  rwa [heq] at hcomp

private def decD (q : Bool × Option Bool) (b : Bool) :
    (Bool × Option Bool) × Option (Bool ⊕ Bool) :=
  match q with
  | (side, none) => ((side, some b), none)
  | (false, some a) =>
    if a == b then ((false, none), some (Sum.inl a)) else ((true, none), none)
  | (true, some a) => ((true, none), some (Sum.inr a))

private def decRun (q : Bool × Option Bool) (s : List Bool) : List (Bool ⊕ Bool) :=
  fstRun decD (fun _ => none) q s

private def decPair (s : List Bool) : List Bool × List Bool :=
  ((decRun (false, none) s).filterMap Sum.getLeft?,
    (decRun (false, none) s).filterMap Sum.getRight?)

private theorem decRun_true_parts (s : List Bool) :
    ∀ buf : Option Bool,
      (decRun (true, buf) s).filterMap Sum.getLeft? = [] ∧
        ((decRun (true, buf) s).filterMap Sum.getRight?).map Sum.inr = decRun (true, buf) s := by
  induction s with
  | nil =>
    intro buf
    simp [decRun, fstRun]
  | cons b s ih =>
    intro buf
    cases buf with
    | none =>
      simpa [decRun, fstRun, decD] using ih (some b)
    | some a =>
      have ih0 := ih none
      simp only [decRun, fstRun, decD, Option.toList_some, List.singleton_append,
        List.filterMap_cons, Sum.getLeft?_inr, Sum.getRight?_inr, List.map_cons]
      exact ⟨ih0.1, congrArg (List.cons (Sum.inr a)) ih0.2⟩

private theorem decRun_false_encode (s : List Bool) :
    ∀ buf : Option Bool,
      ((decRun (false, buf) s).filterMap Sum.getLeft?).map Sum.inl ++
        ((decRun (false, buf) s).filterMap Sum.getRight?).map Sum.inr =
      decRun (false, buf) s := by
  induction s with
  | nil =>
    intro buf
    simp [decRun, fstRun]
  | cons b s ih =>
    intro buf
    cases buf with
    | none =>
      simpa [decRun, fstRun, decD] using ih (some b)
    | some a =>
      by_cases hab : (a == b) = true
      · have ih0 := ih none
        simp only [decRun, fstRun, decD, hab, ↓reduceIte, Option.toList_some, List.singleton_append,
          List.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl, List.map_cons, List.cons_append]
        exact congrArg (List.cons (Sum.inl a)) ih0
      · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
        have ht := decRun_true_parts s none
        simp only [decRun, fstRun, decD, habf, Bool.false_eq_true, ↓reduceIte, Option.toList_none,
          List.nil_append]
        dsimp only [decRun] at ht
        rw [ht.1, List.map_nil, List.nil_append, ht.2]

private theorem cpt_decPair :
    PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodePair decPair := by
  refine fst_polyTime PvsNP.encodeString PvsNP.encodePair decPair decD (fun _ => none) (false, none) ?_
  intro s
  have henc : PvsNP.encodePair (decPair s) =
      (decPair s).1.map Sum.inl ++ (decPair s).2.map Sum.inr := by
    simp [PvsNP.encodePair, Computability.encodingProd, Computability.encodingList]
  rw [henc]
  exact decRun_false_encode s none

private theorem decRun_left_dbl (x rest : List Bool) :
    decRun (false, none) (x.flatMap (fun b => [b, b]) ++ rest) =
      x.map Sum.inl ++ decRun (false, none) rest := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
    simp only [decRun, fstRun, decD, Option.toList_none, List.nil_append, beq_self_eq_true,
      ↓reduceIte, Option.toList_some, List.singleton_append]
    exact congrArg (List.cons (Sum.inl a)) ih

private theorem decRun_right_dbl (y : List Bool) :
    decRun (true, none) (y.flatMap (fun b => [b, b])) = y.map Sum.inr := by
  induction y with
  | nil => rfl
  | cons a y ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons]
    simp only [decRun, fstRun, decD, Option.toList_none, List.nil_append, Option.toList_some,
      List.singleton_append]
    exact congrArg (List.cons (Sum.inr a)) ih

private theorem filterMap_inl_left (x : List Bool) :
    (x.map (Sum.inl : Bool → Bool ⊕ Bool)).filterMap Sum.getLeft? = x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [ih]

private theorem filterMap_inl_right (x : List Bool) :
    (x.map (Sum.inl : Bool → Bool ⊕ Bool)).filterMap Sum.getRight? = [] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [ih]

private theorem filterMap_inr_left (y : List Bool) :
    (y.map (Sum.inr : Bool → Bool ⊕ Bool)).filterMap Sum.getLeft? = [] := by
  induction y with
  | nil => rfl
  | cons b y ih => simp [ih]

private theorem filterMap_inr_right (y : List Bool) :
    (y.map (Sum.inr : Bool → Bool ⊕ Bool)).filterMap Sum.getRight? = y := by
  induction y with
  | nil => rfl
  | cons b y ih => simp [ih]

private theorem decPair_enc (x y : List Bool) :
    decPair (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])) =
      (x, y) := by
  have hrun : decRun (false, none)
      (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])) =
      x.map Sum.inl ++ y.map Sum.inr := by
    rw [List.append_assoc, decRun_left_dbl]
    congr 1
    simp only [List.cons_append, List.nil_append]
    change decRun (true, none) (y.flatMap (fun b => [b, b])) = y.map Sum.inr
    exact decRun_right_dbl y
  simp only [decPair, hrun, List.filterMap_append, filterMap_inl_left, filterMap_inr_left,
    filterMap_inl_right, filterMap_inr_right, List.append_nil, List.nil_append]

theorem main :
    PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeString
      (fun p : List Bool × List Bool =>
        p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])) ∧
    ∃ D : List Bool → List Bool × List Bool,
      PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodePair D ∧
      ∀ x y : List Bool,
        D (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])) = (x, y) :=
  ⟨cpt_enc, decPair, cpt_decPair, decPair_enc⟩

end PvsNP.Units.m2_tm_ab_pair_codec_aux

theorem PvsNP.Units.m2_tm_ab_pair_codec :
    PvsNP.PolyTimeComputable PvsNP.encodePair PvsNP.encodeString
      (fun p : List Bool × List Bool =>
        p.1.flatMap (fun b => [b, b]) ++ [false, true] ++ p.2.flatMap (fun b => [b, b])) ∧
    ∃ D : List Bool → List Bool × List Bool,
      PvsNP.PolyTimeComputable PvsNP.encodeString PvsNP.encodePair D ∧
      ∀ x y : List Bool,
        D (x.flatMap (fun b => [b, b]) ++ [false, true] ++ y.flatMap (fun b => [b, b])) = (x, y) :=
  PvsNP.Units.m2_tm_ab_pair_codec_aux.main
