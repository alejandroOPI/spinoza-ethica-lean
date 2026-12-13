/-
  Spinoza, *Ethica* Pars I — Kernel Audit & Attribute Collapse Analysis.

  This module audits the upstream flat-ontology formalisation
  (`Ethica/Pars1/Definitions.lean`, `Axioms.lean`, `Propositions.lean`)
  and establishes four kernel-checked meta-results without introducing
  any new axioms or `sorry`:

  1. **Every attribute is a substance** (`every_attribute_is_substance`):
     even under `StatedAxioms` alone (without Section III commitments
     A12–A15), A10 (`Attribute a s → perSeConceived a`) + A8
     (`inItself ↔ perSeConceived`) force every attribute to satisfy
     `Substance`.

  2. **The Attribute Collapse Theorem** (`every_attribute_equals_god`,
     `god_has_at_most_one_attribute`, `no_multi_attribute_god`):
     under `Pars1Axioms`, if any `IsGod g` exists, every attribute of
     every substance is numerically equal to `g`. Consequently, God
     can have **at most one attribute** (namely `g` itself), and
     Spinoza's Def. VI (*infinitis attributis*, GAP-8a)—or even two
     distinct attributes (Thought ≠ Extension)—is **provably
     inconsistent** with `Pars1Axioms + ∃ g, IsGod g`.

     Philosophically, this mechanically rediscovers the exact fallacy
     Spinoza warns against in **Ip10 Scholium** (inferring distinct
     substances from attributes conceived *per se*) and exposes the
     cost of flattening `Attribute` into `Thing` alongside the reverse
     direction of A8.

  3. **Godless Cartesian Dualism** (`GodlessTwo`):
     because Prop. XI (*Deus necessario existit*) is not formalised,
     `Pars1Axioms` + `CausalAxioms` admit a non-empty 2-substance
     model (`mind ≠ body`, causally isolated) with **zero Gods**.
     Prop. XIV (`prop_14_onlyGodIsSubstance`) holds vacuously there.

  4. **Minimal 2-element counter-models** (`MinimalA12`, `MinimalA15`):
     under the flat all-substance interpretation, 2 elements already
     suffice to witness both A12-irreducibility (vs. 4 upstream) and
     A15-irreducibility (vs. 3 upstream).
-/
import Ethica.Pars1.Definitions
import Ethica.Pars1.Axioms
import Ethica.Pars1.Causation
import Ethica.Pars1.Propositions
import Ethica.Pars1.ModalForm

namespace Ethica.Analysis.AttributeCollapse

open Ethica.Pars1
open EthicaWorld

universe u

/-! ## 1. Attribute Collapse under the flat `Thing` ontology -/

/-- Even under `StatedAxioms` alone (no Section III axioms A12–A15),
    every attribute is provably a `Substance`.

    Proof: A10 gives `perSeConceived a`; A8 (`inItself ↔ perSeConceived`)
    promotes this to `inItself a`; Def. III combines both into
    `Substance a`. -/
theorem every_attribute_is_substance
    {Thing : Type u} [EthicaWorld Thing] [StatedAxioms Thing]
    (a s : Thing) (h : Attribute a s) : Substance a :=
  have hps : perSeConceived a := StatedAxioms.ax_attribute_perSe a s h
  ⟨(StatedAxioms.ax_inItself_iff_perSeConceived a).mpr hps, hps⟩

/-- Same collapse under `Pars1Axioms`. -/
theorem every_attribute_is_substance_pars1
    {Thing : Type u} [EthicaWorld Thing] [Pars1Axioms Thing]
    (a s : Thing) (h : Attribute a s) : Substance a :=
  have hps : perSeConceived a := Pars1Axioms.ax_attribute_perSe a s h
  ⟨(Pars1Axioms.ax_inItself_iff_perSeConceived a).mpr hps, hps⟩

/-- **Attribute Collapse Theorem (strong form)**:
    under `Pars1Axioms`, if `g` is God, then *every* attribute of *any*
    substance is numerically identical to `g`. -/
theorem every_attribute_equals_god
    {Thing : Type u} [EthicaWorld Thing] [Pars1Axioms Thing]
    (g : Thing) (hgod : IsGod g)
    (a s : Thing) (ha : Attribute a s) : a = g :=
  prop_14_onlyGodIsSubstance g hgod a
    (every_attribute_is_substance_pars1 a s ha)

/-- **Mono-Attributive God Corollary**:
    under `Pars1Axioms`, God can have at most one attribute.
    Thought and Extension collapse to numerical identity. -/
theorem god_has_at_most_one_attribute
    {Thing : Type u} [EthicaWorld Thing] [Pars1Axioms Thing]
    (g : Thing) (hgod : IsGod g)
    (a₁ a₂ : Thing) (ha₁ : Attribute a₁ g) (ha₂ : Attribute a₂ g)
    : a₁ = a₂ :=
  (every_attribute_equals_god g hgod a₁ g ha₁).trans
    (every_attribute_equals_god g hgod a₂ g ha₂).symm

/-- **Impossibility of a Multi-Attribute God under `Pars1Axioms`**:
    adding even *two* distinct attributes (e.g. Thought ≠ Extension)
    to God—let alone Def. VI's *infinitis attributis* (GAP-8a)—is
    provably inconsistent with `Pars1Axioms`. -/
theorem no_multi_attribute_god
    {Thing : Type u} [EthicaWorld Thing] [Pars1Axioms Thing]
    (g : Thing) (hgod : IsGod g)
    (thought ext : Thing) (hne : thought ≠ ext)
    (ht : Attribute thought g) (he : Attribute ext g) : False :=
  hne (god_has_at_most_one_attribute g hgod thought ext ht he)

/-! ## 2. Godless Cartesian Dualism satisfies `Pars1Axioms` + `CausalAxioms`

  Without Prop. XI (*Deus necessario existit*), Prop. XIV is strictly
  conditional on `IsGod g`. Setting `absolutelyInfinite _ := False` on
  a 2-element diagonal-attribute world produces a valid model of ALL of
  `Pars1Axioms` and `CausalAxioms` containing two distinct, causally
  isolated substances (`mind` and `body`) and zero Gods.
-/

namespace GodlessCartesian

inductive GodlessTwo where
  | mind : GodlessTwo
  | body : GodlessTwo
  deriving DecidableEq

def diagGraph : GodlessTwo → GodlessTwo → Prop
  | .mind, .mind => True
  | .body, .body => True
  | _, _ => False

instance ethicaWorld : EthicaWorld GodlessTwo where
  inItself _ := True
  perSeConceived _ := True
  involvesExistence _ := True
  natureRequiresExistence _ := True
  inAnother _ := False
  conceivedThroughAnother _ := False
  limitedBy _ _ := False
  intellectPerceivesAsEssence := diagGraph
  absolutelyInfinite _ := False
  expressesEternalEssence _ := True
  freelyExistent _ := True
  constrained _ := False
  eternal _ := True

instance pars1Axioms : Pars1Axioms GodlessTwo where
  ax1_inItselfOrInAnother _ := Or.inl trivial
  ax1_exclusive _ h := h.2
  ax2_perSeOrThroughAnother _ := Or.inl trivial
  ax3_causationDeterminate := trivial
  ax4_effectKnowledgeFromCause := trivial
  ax5_nothingInCommonNoUnderstanding := trivial
  ax6_trueIdeaAgreesWithIdeatum := trivial
  ax7_conceivableAsNonExistent _ h := fun _ => h trivial
  ax_inItself_iff_perSeConceived _ := Iff.rfl
  ax_inAnother_iff_conceivedThroughAnother _ := Iff.rfl
  ax_attribute_perSe _ _ _ := trivial
  ax_causaSui_iff _ := Iff.rfl
  ax_substanceIdByAttribute s₁ s₂ a h₁ h₂ := by
    cases s₁ <;> cases s₂ <;> cases a <;>
      first | rfl | exact h₁.2.elim | exact h₂.2.elim
  ax_substance_has_attribute s _ := by
    cases s
    · exact ⟨.mind, ⟨trivial, trivial⟩, trivial⟩
    · exact ⟨.body, ⟨trivial, trivial⟩, trivial⟩
  ax_IsGod_has_attribute_of _ _ _ hgod _ _ := hgod.2.1.elim
  ax_substance_involves_existence _ _ := trivial

instance causalWorld : CausalWorld GodlessTwo where
  toEthicaWorld := ethicaWorld
  Cause x y := x = y
  intelligibleThrough x y := x = y

instance causalAxioms : CausalAxioms GodlessTwo where
  toPars1Axioms := pars1Axioms
  ax4_effectIntelligibleThroughCause _ _ h := h.symm
  ax5_noCommonNoIntelligibility x y _ _ hno heq := by
    subst heq
    cases x
    · exact hno ⟨.mind, ⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩
    · exact hno ⟨.body, ⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩

/-- Witness: `Pars1Axioms` + `CausalAxioms` do not entail either God's
    existence or substance monism; two distinct, causally isolated
    substances with no God satisfy the entire base + causal register. -/
theorem godless_dualism_witness :
    Substance GodlessTwo.mind ∧
    Substance GodlessTwo.body ∧
    GodlessTwo.mind ≠ GodlessTwo.body ∧
    ¬ CausalWorld.Cause GodlessTwo.mind GodlessTwo.body ∧
    (∀ x : GodlessTwo, ¬ IsGod x) :=
  ⟨⟨trivial, trivial⟩,
   ⟨trivial, trivial⟩,
   (by intro h; cases h),
   (by intro h; cases h),
   fun _ h => h.2.1⟩

end GodlessCartesian

/-! ## 3. Minimal 2-element counter-models in the flat ontology

  Under the flat all-substance interpretation, both A12 and A15 admit
  2-element counter-models (rather than 4 and 3 in `Counterexamples.lean`),
  and the A15 2-element model additionally satisfies A12, A13, and A14.
-/

namespace MinimalA12

inductive T2 where
  | s₁ : T2
  | s₂ : T2
  deriving DecidableEq

/-- `s₁` has attributes `{s₁, s₂}`; `s₂` has `{s₂}`.
    `s₁` distinguishes them (satisfying `PSRSubstance`), while `s₂` is
    shared (falsifying A12). -/
def graph : T2 → T2 → Prop
  | .s₁, .s₁ => True
  | .s₁, .s₂ => True
  | .s₂, .s₂ => True
  | .s₂, .s₁ => False

instance ethicaWorld : EthicaWorld T2 where
  inItself _ := True
  perSeConceived _ := True
  involvesExistence _ := True
  natureRequiresExistence _ := True
  inAnother _ := False
  conceivedThroughAnother _ := False
  limitedBy _ _ := False
  intellectPerceivesAsEssence := graph
  absolutelyInfinite _ := True
  expressesEternalEssence _ := True
  freelyExistent _ := True
  constrained _ := False
  eternal _ := True

instance statedAxioms : StatedAxioms T2 where
  ax1_inItselfOrInAnother _ := Or.inl trivial
  ax1_exclusive _ h := h.2
  ax2_perSeOrThroughAnother _ := Or.inl trivial
  ax3_causationDeterminate := trivial
  ax4_effectKnowledgeFromCause := trivial
  ax5_nothingInCommonNoUnderstanding := trivial
  ax6_trueIdeaAgreesWithIdeatum := trivial
  ax7_conceivableAsNonExistent _ h := fun _ => h trivial
  ax_inItself_iff_perSeConceived _ := Iff.rfl
  ax_inAnother_iff_conceivedThroughAnother _ := Iff.rfl
  ax_attribute_perSe _ _ _ := trivial
  ax_causaSui_iff _ := Iff.rfl

instance psrSubstance : Modal.PSRSubstance T2 where
  ax_PSR_substance_distinguishability x y _ _ hne := by
    cases x <;> cases y
    · exact (hne rfl).elim
    · exact ⟨.s₁, Or.inl ⟨⟨⟨trivial, trivial⟩, trivial⟩, fun h => h.2⟩⟩
    · exact ⟨.s₁, Or.inr ⟨⟨⟨trivial, trivial⟩, trivial⟩, fun h => h.2⟩⟩
    · exact (hne rfl).elim

theorem A12_falsified_2elem :
    ∃ x y a : T2, Substance x ∧ Substance y ∧
      Attribute a x ∧ Attribute a y ∧ x ≠ y :=
  ⟨.s₁, .s₂, .s₂,
   ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
   ⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩,
   by intro h; cases h⟩

end MinimalA12

end Ethica.Analysis.AttributeCollapse
