import BurtonTranslationGap.Freedom
import GodFreedomImmortality.Triad

/-
# The same two renderings, inside the cited Scott frame

`god-freedom-immortality` (commit `3953154`) proves, in its rigid-`Positive`
encoding, that `ContingentR` is incompatible with Scott's A1, A2, A3, and
A5R on a universal frame, and that `KantPracticalFreedom` is a different
`Prop`: the practical-triad toy satisfies the frame together with that
postulate, and the postulate is not derived from the frame.

This file does not re-prove modal collapse. It applies
`ContingentR_incompatible_with_Universal_Scott` and the toy witnesses
`TriadToy.hA1`–`hA5R`, `TriadToy.canDetermine`, and `TriadToy.hFreedom`.
The package's README attributes the collapse to Sobel and to Benzmüller
et al., and calls the formalization there a rediscovery. That attribution
is not repeated here as a novelty claim.

Hypothesis, carried over from `Freedom.lean`: the two predicates are rival
renderings of the labelled freedom claim. This file proves they do not have
the same status in the frame. It does not prove that either predicate is
what an informal text meant.

What the two scenes become, once the frame is named:

* `PracticalOnly` is universal, carries the package's one-world Scott toy,
  satisfies practical determination, and refutes contingency. That direction
  of the diff sits inside the frame.
* `ContingencyOnly` is universal and satisfies contingency. Scott's A1, A2,
  A3, and A5R cannot all hold on it. That direction of the diff is exactly
  what the frame rules out.
-/

namespace BurtonTranslationGap

open GodFreedomImmortality

/-- Rendering P is the package's `KantPracticalFreedom` on `canDetermine`. -/
theorem freedomAsPractical_is_KantPracticalFreedom (S : FreedomScene) :
    freedomAsPractical S = KantPracticalFreedom S.canDetermine := rfl

/-- Rendering C is existential closure of the package's `ContingentAct`,
reading the act as a property of a dummy individual. -/
theorem freedomAsContingency_iff_ContingentAct (S : FreedomScene) :
    freedomAsContingency S ↔
      ∃ w : S.W, ∃ a : S.Agent, ∃ α : S.Act,
        ContingentAct S.R (fun v (_ : Unit) => S.holds v a α) w () :=
  Iff.rfl

/-- `ContingencyOnly` really is a universal frame. Proved here so the later
exclusion is not an exclusion of a non-universal relation. -/
theorem contingencyOnly_frame_is_universal :
    Universal ContingencyOnly.scene.R :=
  ContingencyOnly.sees_every_world

/-! ## The diff, one direction inside the frame and one direction shut out -/

/-- **The practical witness sits in universal Scott.**
The package's one-world toy (`TriadToy`) supplies A1, A2, A3, and A5R.
`PracticalOnly.scene` is that same one-world universal relation, with
practical determination true and contingency false. -/
theorem practical_witness_compatible_with_universal_scott :
    A1 TriadToy.Positive ∧
    A2 TriadToy.Positive ∧
    A3 TriadToy.Positive ∧
    A5R PracticalOnly.scene.R TriadToy.Positive ∧
    Universal PracticalOnly.scene.R ∧
    freedomAsPractical PracticalOnly.scene ∧
    ¬ freedomAsContingency PracticalOnly.scene :=
  ⟨TriadToy.hA1, TriadToy.hA2, TriadToy.hA3, TriadToy.hA5R,
    fun _ _ => trivial, PracticalOnly.practical, PracticalOnly.not_contingency⟩

/-- **The contingency witness excludes universal Scott.**
`ContingencyOnly` is universal and contingent, so for every individual
type there is no `Positive` for which A1, A2, A3, and A5R hold together
on it. The proof is the package's
`ContingentR_incompatible_with_Universal_Scott`. -/
theorem contingency_witness_incompatible_with_universal_scott
    {Ind : Type} (Positive : Property ContingencyOnly.TwoWorld Ind → Prop) :
    ¬ (A1 Positive ∧ A2 Positive ∧ A3 Positive ∧
        A5R ContingencyOnly.scene.R Positive) := by
  intro h
  have hC : ContingentR ContingencyOnly.scene.R
      (fun w => w = ContingencyOnly.TwoWorld.here)
      ContingencyOnly.TwoWorld.here := by
    refine ⟨rfl, ?_⟩
    refine ⟨ContingencyOnly.TwoWorld.there, ?_⟩
    constructor
    · trivial
    · intro heq
      cases heq
  exact ContingentR_incompatible_with_Universal_Scott
    ContingencyOnly.scene.R contingencyOnly_frame_is_universal Positive
    h.1 h.2.1 h.2.2.1 h.2.2.2
    (fun w => w = ContingencyOnly.TwoWorld.here)
    ContingencyOnly.TwoWorld.here hC

/-! ## Independence of the practical rendering -/

/-- No agent determines an act. -/
def noDetermination : Unit → Unit → Prop := fun _ _ => False

theorem noDetermination_not_practical :
    ¬ KantPracticalFreedom noDetermination := by
  intro h
  obtain ⟨_, hdet⟩ := h ()
  exact hdet

/-- **Practical determination is independent of the frame.**
Beside one and the same universal Scott toy, `KantPracticalFreedom` holds
for `TriadToy.canDetermine` and fails for `noDetermination`. The frame does
not derive the practical rendering, and it does not refute it. -/
theorem practical_independent_of_universal_scott :
    (∃ cd : Unit → Unit → Prop,
      KantPracticalFreedom cd ∧
      Universal (universalRel Unit) ∧
      A1 TriadToy.Positive ∧ A2 TriadToy.Positive ∧
      A3 TriadToy.Positive ∧ A5R (universalRel Unit) TriadToy.Positive) ∧
    (∃ cd : Unit → Unit → Prop,
      ¬ KantPracticalFreedom cd ∧
      Universal (universalRel Unit) ∧
      A1 TriadToy.Positive ∧ A2 TriadToy.Positive ∧
      A3 TriadToy.Positive ∧ A5R (universalRel Unit) TriadToy.Positive) :=
  ⟨⟨TriadToy.canDetermine, TriadToy.hFreedom, universalRel_is_universal Unit,
      TriadToy.hA1, TriadToy.hA2, TriadToy.hA3, TriadToy.hA5R⟩,
   ⟨noDetermination, noDetermination_not_practical, universalRel_is_universal Unit,
      TriadToy.hA1, TriadToy.hA2, TriadToy.hA3, TriadToy.hA5R⟩⟩

/-- **The frame refutes the contingency rendering** for every world-proposition,
not only for acts. This is the package theorem, under the same hypotheses. -/
theorem universal_scott_refutes_every_contingent_proposition
    {W Ind : Type} (R : Access W) (hU : Universal R)
    (Positive : Property W Ind → Prop)
    (hA1 : A1 Positive) (hA2 : A2 Positive)
    (hA3 : A3 Positive) (hA5 : A5R R Positive)
    (φ : W → Prop) (w : W) :
    ¬ ContingentR R φ w :=
  ContingentR_incompatible_with_Universal_Scott R hU Positive hA1 hA2 hA3 hA5 φ w

/-- **Main theorem (the frame splits the renderings).**
Under A1, A2, A3, A5R, and `Universal`, every `ContingentR` fails, while
`KantPracticalFreedom` is neither a consequence nor a contradiction of that
same toy frame. A certificate of the refutation is a certificate about the
contingency rendering. -/
theorem frame_splits_freedom_renderings :
    (∀ (W Ind : Type) (R : Access W) (Positive : Property W Ind → Prop),
      Universal R → A1 Positive → A2 Positive → A3 Positive → A5R R Positive →
      ∀ (φ : W → Prop) (w : W), ¬ ContingentR R φ w) ∧
    ((∃ cd : Unit → Unit → Prop,
        KantPracticalFreedom cd ∧
        Universal (universalRel Unit) ∧
        A1 TriadToy.Positive ∧ A2 TriadToy.Positive ∧
        A3 TriadToy.Positive ∧ A5R (universalRel Unit) TriadToy.Positive) ∧
      (∃ cd : Unit → Unit → Prop,
        ¬ KantPracticalFreedom cd ∧
        Universal (universalRel Unit) ∧
        A1 TriadToy.Positive ∧ A2 TriadToy.Positive ∧
        A3 TriadToy.Positive ∧ A5R (universalRel Unit) TriadToy.Positive)) :=
  ⟨fun W Ind R Positive hU hA1 hA2 hA3 hA5 φ w =>
      universal_scott_refutes_every_contingent_proposition (W := W) (Ind := Ind)
        R hU Positive hA1 hA2 hA3 hA5 φ w,
    practical_independent_of_universal_scott⟩

/-- The cited package already shows that dropping `Universal`, and keeping
an S5 frame, does not rule `ContingentR` out. Restated so this build checks
that the universal hypothesis is load-bearing for the refutation above.
Not a new countermodel. -/
theorem cited_S5_scott_does_not_rule_out_ContingentR :
    ∃ (W Ind : Type) (R : Access W) (Positive : Property W Ind → Prop)
      (φ : W → Prop) (w : W),
      S5Frame R ∧ ¬ Universal R ∧
      A1 Positive ∧ A2 Positive ∧ A3 Positive ∧ A5R R Positive ∧
      ContingentR R φ w ∧ ¬ ModalCollapseAt R w :=
  S5_Scott_does_not_rule_out_ContingentR

end BurtonTranslationGap
