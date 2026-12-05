import BurtonTranslationGap.Gap

/-
# Two renderings of one labelled freedom claim

The informal claim is the label `freedomClaim`. This file contains no
quotation. It does not assert that either rendering is what Kant wrote.

The two statements are the two shapes `god-freedom-immortality` already
keeps apart (`GodFreedomImmortality/Freedom.lean`):

* `freedomAsContingency` — an act obtains at a world and fails at an
  accessible world. Same shape as that package's `ContingentAct`.
* `freedomAsPractical` — every agent can determine some act. Same shape as
  that package's `KantPracticalFreedom`.

Hypothesis, not a checked claim about a text: both are formalizations one
might offer for a single informal claim about freedom. Competence and
fidelity are not certified here. What is certified is that the two
statements are not equivalent. The witnesses are two finite scenes, and
this file does not use Scott's hypotheses. `ScottFrame.lean` is where the
frame enters, after the diff.
-/

namespace BurtonTranslationGap

/-- Label only. Sharing it records that this repository compares the two
renderings below as rivals. It does not certify that they formalize one
sentence of a book. -/
def freedomClaim : InformalClaim where
  tag := "freedom"

/-- Signature on which both renderings are stated, so the diff compares
predicates on one type.

`holds w a α` — act `α` of agent `a` obtains at world `w`.
`canDetermine a α` — agent `a` can determine act `α`.

The two fields are separate, as `ContingentAct` and `KantPracticalFreedom`
are separate in the cited package. -/
structure FreedomScene where
  W : Type
  R : W → W → Prop
  Agent : Type
  Act : Type
  holds : W → Agent → Act → Prop
  canDetermine : Agent → Act → Prop

/-- Rendering C. Some act obtains here and fails at an accessible world. -/
def freedomAsContingency (S : FreedomScene) : Prop :=
  ∃ w : S.W, ∃ a : S.Agent, ∃ α : S.Act,
    S.holds w a α ∧ ∃ v : S.W, S.R w v ∧ ¬ S.holds v a α

/-- Rendering P. Every agent can determine some act. -/
def freedomAsPractical (S : FreedomScene) : Prop :=
  ∀ a : S.Agent, ∃ α : S.Act, S.canDetermine a α

/-- The practical rendering, tagged as a rendering of `freedomClaim`. -/
def practicalRendering : ClaimRendering freedomClaim FreedomScene where
  label := "practical-determination"
  statement := freedomAsPractical

/-- The contingency rendering, tagged as a rendering of the same claim. -/
def contingencyRendering : ClaimRendering freedomClaim FreedomScene where
  label := "contingency"
  statement := freedomAsContingency

/-! ## Scene: practical holds, contingency fails

One world. The only act obtains there. The only agent can determine it.
Accessibility is total. Nothing fails at an accessible world, so the
contingency rendering is false. The practical rendering is true.
-/

namespace PracticalOnly

def scene : FreedomScene where
  W := Unit
  R := fun _ _ => True
  Agent := Unit
  Act := Unit
  holds := fun _ _ _ => True
  canDetermine := fun _ _ => True

theorem practical : freedomAsPractical scene :=
  fun _ => ⟨(), True.intro⟩

theorem not_contingency : ¬ freedomAsContingency scene := by
  intro ⟨_, _, _, _, ⟨_, _, hn⟩⟩
  exact hn True.intro

end PracticalOnly

/-! ## Scene: contingency holds, practical fails

Two worlds, `here` and `there`. Accessibility is total. The only act
obtains at `here` and fails at `there`. The agent determines nothing, so
the practical rendering is false.
-/

namespace ContingencyOnly

inductive TwoWorld where
  | here
  | there

def scene : FreedomScene where
  W := TwoWorld
  R := fun _ _ => True
  Agent := Unit
  Act := Unit
  holds := fun w _ _ => w = TwoWorld.here
  canDetermine := fun _ _ => False

theorem contingency : freedomAsContingency scene := by
  refine ⟨TwoWorld.here, (), (), ?_⟩
  constructor
  · rfl
  · refine ⟨TwoWorld.there, ?_⟩
    constructor
    · trivial
    · intro h
      cases h

theorem not_practical : ¬ freedomAsPractical scene := by
  intro h
  obtain ⟨_, hdet⟩ := h ()
  exact hdet

/-- The accessibility of this scene relates every world to every world. -/
theorem sees_every_world (w v : TwoWorld) : scene.R w v := trivial

end ContingencyOnly

/-- **Main theorem (the diff).**
On `PracticalOnly.scene`, practical determination holds and contingency
fails. On `ContingencyOnly.scene`, contingency holds and practical
determination fails. The two statements, compared before any Scott
hypothesis, disagree in both directions. -/
theorem freedom_statement_diff :
    (freedomAsPractical PracticalOnly.scene ∧
        ¬ freedomAsContingency PracticalOnly.scene) ∧
    (freedomAsContingency ContingencyOnly.scene ∧
        ¬ freedomAsPractical ContingencyOnly.scene) :=
  ⟨⟨PracticalOnly.practical, PracticalOnly.not_contingency⟩,
   ⟨ContingencyOnly.contingency, ContingencyOnly.not_practical⟩⟩

/-- The same diff, as `NotEquivalent` of the two renderings of
`freedomClaim`. -/
theorem freedom_renderings_not_equivalent :
    NotEquivalent practicalRendering.statement contingencyRendering.statement :=
  ⟨⟨PracticalOnly.scene, PracticalOnly.practical, PracticalOnly.not_contingency⟩,
   ⟨ContingencyOnly.scene, ContingencyOnly.contingency, ContingencyOnly.not_practical⟩⟩

/-- Neither rendering's universal closure entails the other. -/
theorem freedom_neither_entails_the_other :
    ¬ (∀ S : FreedomScene, freedomAsPractical S → freedomAsContingency S) ∧
      ¬ (∀ S : FreedomScene, freedomAsContingency S → freedomAsPractical S) :=
  neither_entails_the_other freedom_renderings_not_equivalent

/-- A certificate of either rendering does not yield the other. -/
theorem freedom_certificate_does_not_transfer :
    ¬ (∀ S : FreedomScene, Certificate freedomAsPractical S → freedomAsContingency S) ∧
      ¬ (∀ S : FreedomScene, Certificate freedomAsContingency S → freedomAsPractical S) :=
  certificate_does_not_transfer freedom_renderings_not_equivalent

end BurtonTranslationGap
