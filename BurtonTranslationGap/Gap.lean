/-
# The translation gap, as a statement about two renderings

An informal claim, inside this development, is a label. A rendering of it is
a predicate on a shared signature. Burton's test, as this repository
understands it, is to compare the two predicates before looking at anyone's
proof: if neither entails the other, a certificate of one is a certificate
of that rendering.

Nothing in this file says that a label matches a sentence of Aristotle,
Kant, or anyone else. Sharing a label is data the file's author wrote down.
-/

namespace BurtonTranslationGap

/-- A name for an informal claim. The `tag` is a string for the reader.
It is not a meaning, and it is not a quotation. -/
structure InformalClaim where
  tag : String

/-- A rendering is a predicate on a signature `α`.
Two people formalizing one claim produce two of these.
The comparison below uses only the predicates.
`FreedomScene` lives in `Type 1`, so the signature is universe-polymorphic. -/
abbrev Rendering.{u} (α : Type u) := α → Prop

/-- Two renderings offered for one labelled claim. -/
structure ClaimRendering.{u} (c : InformalClaim) (α : Type u) where
  label : String
  statement : Rendering α

/-- Each rendering holds somewhere the other fails. -/
def NotEquivalent.{u} {α : Type u} (r₁ r₂ : Rendering α) : Prop :=
  (∃ x : α, r₁ x ∧ ¬ r₂ x) ∧ (∃ x : α, r₂ x ∧ ¬ r₁ x)

/-- A certificate of a rendering at a carrier is a proof of that predicate
at that carrier. There is no field for fidelity to an informal text. -/
structure Certificate.{u} {α : Type u} (r : Rendering α) (x : α) where
  checked : r x

/-- If the renderings are not equivalent, neither universal closure entails
the other. This is the statement-level diff. -/
theorem neither_entails_the_other.{u} {α : Type u} {r₁ r₂ : Rendering α}
    (h : NotEquivalent r₁ r₂) :
    ¬ (∀ x : α, r₁ x → r₂ x) ∧ ¬ (∀ x : α, r₂ x → r₁ x) := by
  constructor
  · intro hAll
    obtain ⟨x, hx, hn⟩ := h.1
    exact hn (hAll x hx)
  · intro hAll
    obtain ⟨x, hx, hn⟩ := h.2
    exact hn (hAll x hx)

/-- If the renderings are not equivalent, a certificate of one does not
yield the other. -/
theorem certificate_does_not_transfer.{u} {α : Type u} {r₁ r₂ : Rendering α}
    (h : NotEquivalent r₁ r₂) :
    ¬ (∀ x : α, Certificate r₁ x → r₂ x) ∧
      ¬ (∀ x : α, Certificate r₂ x → r₁ x) := by
  constructor
  · intro hAll
    obtain ⟨x, hx, hn⟩ := h.1
    exact hn (hAll x ⟨hx⟩)
  · intro hAll
    obtain ⟨x, hx, hn⟩ := h.2
    exact hn (hAll x ⟨hx⟩)

end BurtonTranslationGap
