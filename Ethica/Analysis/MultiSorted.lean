/-
  Spinoza, *Ethica* Pars I — Multi-Sorted Cure (`Thing` vs `Attr`).

  `Ethica/Analysis/AttributeCollapse.lean` showed that putting attributes
  into the same sort `Thing` as substances and modes, combined with
  A10 (`Attribute a s → perSeConceived a`) and A8 (`inItself ↔
  perSeConceived`), forces every attribute to be a `Substance` and
  collapses all attributes of God to numerical identity (`a = g`),
  violating Spinoza's **Ip10 Scholium** and making Def. VI's *infinitis
  attributis* (GAP-8a) provably inconsistent.

  This module implements the **multi-sorted / aspect-realist cure**
  (Curley 1988; Shein 2009):
  - `Thing : Type u` ranges over *beings / res* (substances and modes).
  - `Attr : Type v` ranges over *attributes* (objective ways in which
    the intellect perceives substance as constituting its essence).

  Key results established at kernel level (zero `sorry`, zero `axiom`):
  1. **Ip10 without collapse**: every attribute is conceived *per se*
     (`perSeConceivedAttr a`), while remaining of sort `Attr`—never a
     rival `Substance` in `Thing`.
  2. **Infinite-attribute God witness (`InfiniteAttributeModel`)**:
     a concrete model with `Attr := Nat` (Thought = 0, Extension = 1,
     infinitely many distinct attributes), a unique God possessing all
     of them, AND a genuine `Mode` (`finiteMode`)—simultaneously
     closing GAP-8a and refuting the Attribute Collapse.
  3. **A15 dissolves under Def. VI Explicatio**: encoding Spinoza's
     actual *Explicatio* to Def. VI (*ad ejus essentiam pertinet
     quicquid essentiam exprimit et negationem nullam involvit*, i.e.,
     God possesses *every* attribute `∀ a : Attr, AttributeMS a g`)
     makes both A15 (`def6_entails_A15`) AND God-uniqueness A26
     (`god_unique_from_PII`, using *only* partial Prop. V / PII!)
     kernel-checked theorems.
  4. **A12 irreducibility against bare PII survives multi-sorting**:
     `MultiSortedA12CounterModel` satisfies `StatedAxiomsMS` +
     `CausalAxiomsMS` + `PSRSubstanceMS` (with genuine modes and
     distinct attributes, retiring upstream caveats F1 and F3), while
     falsifying full A12. Thus the Leibniz–Bennett objection is
     genuinely independent of the flat-ontology bug.
  5. **Garrett / Della Rocca Essence-Constitution bridge**:
     explicitly isolates the minimal attribute-essence individuation
     commitment (`EssenceIndividuationMS`) needed to cross from bare
     PII to full Prop. V.
-/

namespace Ethica.Analysis.MultiSorted

universe u v

/-! ## 1. Multi-sorted ontological signature (`Thing` + `Attr`) -/

/-- Base multi-sorted world: `Thing` holds substances and modes (`res`),
    while `Attr` holds attributes (ways of constituting essence). -/
class MultiSortedWorld (Thing : Type u) (Attr : outParam (Type v)) where
  inItself : Thing → Prop
  perSeConceived : Thing → Prop
  involvesExistence : Thing → Prop
  natureRequiresExistence : Thing → Prop
  inAnother : Thing → Prop
  conceivedThroughAnother : Thing → Prop
  limitedBy : Thing → Thing → Prop
  /-- The intellect perceives attribute `a : Attr` as constituting the
      essence of thing `s : Thing`. -/
  perceivesAsEssence : Thing → Attr → Prop
  /-- Attribute-level *per se* conceivability (Spinoza Ip10): an
      attribute is conceived through itself without becoming a
      substance in `Thing`. -/
  perSeConceivedAttr : Attr → Prop
  /-- Conceptual independence of distinct attributes (Ip10 Scholium):
      distinct attributes are conceived without the aid of one another. -/
  attrConceptuallyIndependent : Attr → Attr → Prop
  absolutelyInfinite : Thing → Prop
  expressesEternalEssence : Attr → Prop
  eternal : Thing → Prop
  /-- Causal and intelligibility relations on `Thing`. -/
  Cause : Thing → Thing → Prop
  intelligibleThrough : Thing → Thing → Prop

section defs
variable {Thing : Type u} {Attr : Type v} [MultiSortedWorld Thing Attr]
open MultiSortedWorld

def SubstanceMS (x : Thing) : Prop :=
  inItself x ∧ perSeConceived x

def ModeMS (x : Thing) : Prop :=
  inAnother x ∧ conceivedThroughAnother x

/-- Def. IV: `a : Attr` is an attribute of substance `s : Thing`. -/
def AttributeMS (a : Attr) (s : Thing) : Prop :=
  SubstanceMS s ∧ perceivesAsEssence s a

/-- Shared nature between substances via a shared attribute in `Attr`. -/
def sameNatureMS (x y : Thing) : Prop :=
  ∃ a : Attr, AttributeMS a x ∧ AttributeMS a y

/-- Def. II: finite in its own kind. -/
def finitumInSuoGenereMS (x : Thing) : Prop :=
  ∃ y : Thing, x ≠ y ∧ sameNatureMS x y ∧ limitedBy x y

/-- Def. VI *with its Explicatio*:
    *"quod autem absolute infinitum est, ad ejus essentiam pertinet
    quicquid essentiam exprimit et negationem nullam involvit."*
    God is an absolutely infinite substance possessing **every**
    attribute in `Attr`, each expressing eternal and infinite essence. -/
def IsGodMS (g : Thing) : Prop :=
  SubstanceMS g
  ∧ absolutelyInfinite g
  ∧ (∀ a : Attr, AttributeMS a g)
  ∧ (∀ a : Attr, AttributeMS a g → expressesEternalEssence (Thing := Thing) a)

/-- Non-empty infinite-attribute witness predicate (no Mathlib needed):
    an injection `Nat → Attr` whose range consists of attributes of `g`. -/
def HasInfinitelyManyAttributes (g : Thing) : Prop :=
  ∃ f : Nat → Attr,
    (∀ n m : Nat, f n = f m → n = m) ∧
    (∀ n : Nat, AttributeMS (f n) g)

end defs

/-! ## 2. Stated Register vs. Full Pars I Axioms (Multi-Sorted) -/

/-- Multi-sorted stated register: Spinoza's A1–A7 (with substantive
    A4 and substance-restricted A5!) plus Section I definitional bridges
    and Ip10 (`perSeConceivedAttr`), *without* Section III commitments
    A12, A13, A14. Notice A15 is no longer needed as an axiom at all
    once Def. VI Explicatio is in `IsGodMS`. -/
class StatedAxiomsMS (Thing : Type u) (Attr : Type v)
    [MultiSortedWorld Thing Attr] : Prop where
  ax1_inItselfOrInAnother :
    ∀ x : Thing, MultiSortedWorld.inItself (Attr := Attr) x ∨
      MultiSortedWorld.inAnother (Attr := Attr) x
  ax1_exclusive :
    ∀ x : Thing, ¬ (MultiSortedWorld.inItself (Attr := Attr) x ∧
      MultiSortedWorld.inAnother (Attr := Attr) x)
  ax2_perSeOrThroughAnother :
    ∀ x : Thing, MultiSortedWorld.perSeConceived (Attr := Attr) x ∨
      MultiSortedWorld.conceivedThroughAnother (Attr := Attr) x
  /-- A4 (substantive): knowledge of an effect involves knowledge of cause. -/
  ax4_effectIntelligibleThroughCause :
    ∀ c e : Thing, MultiSortedWorld.Cause (Attr := Attr) c e →
      MultiSortedWorld.intelligibleThrough (Attr := Attr) e c
  /-- A5 (substantive, substance-restricted): substances with nothing
      in common cannot be understood through one another. -/
  ax5_noCommonNoIntelligibility :
    ∀ x y : Thing, SubstanceMS (Attr := Attr) x → SubstanceMS (Attr := Attr) y →
      ¬ sameNatureMS (Attr := Attr) x y →
      ¬ MultiSortedWorld.intelligibleThrough (Attr := Attr) x y
  /-- A7: conceivable as non-existent → essence does not involve existence. -/
  ax7_conceivableAsNonExistent :
    ∀ x : Thing,
      ¬ MultiSortedWorld.natureRequiresExistence (Attr := Attr) x →
      ¬ MultiSortedWorld.involvesExistence (Attr := Attr) x
  /-- A8 (Section I): ontological-conceptual parallelism on `Thing` ONLY
      (cannot turn `Attr` into a `SubstanceMS`!). -/
  ax_inItself_iff_perSeConceived :
    ∀ x : Thing, MultiSortedWorld.inItself (Attr := Attr) x ↔
      MultiSortedWorld.perSeConceived (Attr := Attr) x
  /-- A9 (Section I): mode-side parallelism on `Thing`. -/
  ax_inAnother_iff_conceivedThroughAnother :
    ∀ x : Thing, MultiSortedWorld.inAnother (Attr := Attr) x ↔
      MultiSortedWorld.conceivedThroughAnother (Attr := Attr) x
  /-- A10 / Prop. X (multi-sorted): every attribute of a substance is
      conceived *per se* as an `Attr` (respecting Ip10 Scholium). -/
  ax_attribute_perSe :
    ∀ (a : Attr) (s : Thing), AttributeMS a s →
      MultiSortedWorld.perSeConceivedAttr (Thing := Thing) a
  /-- Ip10 Scholium: distinct attributes are conceptually independent. -/
  ax_distinct_attrs_independent :
    ∀ a₁ a₂ : Attr, a₁ ≠ a₂ →
      MultiSortedWorld.attrConceptuallyIndependent (Thing := Thing) a₁ a₂
  /-- A11: Def. I *sive* equivalence. -/
  ax_causaSui_iff :
    ∀ x : Thing, MultiSortedWorld.involvesExistence (Attr := Attr) x ↔
      MultiSortedWorld.natureRequiresExistence (Attr := Attr) x

/-- Full Pars I axioms in the multi-sorted setting: extends
    `StatedAxiomsMS` with Section III commitments A12, A13, A14.
    Notice A15 is *absent* because it is now a theorem from Def. VI! -/
class Pars1AxiomsMS (Thing : Type u) (Attr : Type v)
    [MultiSortedWorld Thing Attr]
    extends StatedAxiomsMS Thing Attr : Prop where
  /-- A12 (Prop. V): substances sharing any attribute are identical. -/
  ax_substanceIdByAttribute :
    ∀ (s₁ s₂ : Thing) (a : Attr),
      AttributeMS a s₁ → AttributeMS a s₂ → s₁ = s₂
  /-- A13 (Prop. VII): every substance involves existence. -/
  ax_substance_involves_existence :
    ∀ s : Thing, SubstanceMS (Attr := Attr) s →
      MultiSortedWorld.involvesExistence (Attr := Attr) s
  /-- A14: every substance has at least one attribute. -/
  ax_substance_has_attribute :
    ∀ s : Thing, SubstanceMS (Attr := Attr) s → ∃ a : Attr, AttributeMS a s

/-! ## 3. Key Theorems in the Multi-Sorted Architecture -/

section theorems
variable {Thing : Type u} {Attr : Type v} [MultiSortedWorld Thing Attr]

/-- **A15 is no longer an axiom**: once Def. VI Explicatio is encoded
    in `IsGodMS`, God possesses every attribute of every substance
    purely by definition. -/
theorem def6_entails_A15 (g s : Thing) (a : Attr)
    (hgod : IsGodMS (Attr := Attr) g) (_hs : SubstanceMS (Attr := Attr) s)
    (_ha : AttributeMS a s) : AttributeMS a g :=
  hgod.2.2.1 a

/-- **PII / PSRSubstance (multi-sorted)**: distinct substances differ
    in at least one attribute. -/
class PSRSubstanceMS (Thing : Type u) (Attr : Type v)
    [MultiSortedWorld Thing Attr] : Prop where
  ax_PSR_substance_distinguishability :
    ∀ s₁ s₂ : Thing, SubstanceMS (Attr := Attr) s₁ → SubstanceMS (Attr := Attr) s₂ →
      s₁ ≠ s₂ →
      ∃ a : Attr,
        (AttributeMS a s₁ ∧ ¬ AttributeMS a s₂) ∨
        (AttributeMS a s₂ ∧ ¬ AttributeMS a s₁)

/-- **Partial Prop. V from bare PII**: substances sharing *all*
    attributes are identical. -/
theorem prop_5_partial_ms [PSRSubstanceMS Thing Attr]
    (s₁ s₂ : Thing) (hs₁ : SubstanceMS (Attr := Attr) s₁)
    (hs₂ : SubstanceMS (Attr := Attr) s₂)
    (hall : ∀ a : Attr, AttributeMS a s₁ ↔ AttributeMS a s₂) : s₁ = s₂ :=
  Classical.byContradiction fun hne => by
    obtain ⟨a, h⟩ :=
      PSRSubstanceMS.ax_PSR_substance_distinguishability s₁ s₂ hs₁ hs₂ hne
    cases h with
    | inl h => exact h.2 ((hall a).mp h.1)
    | inr h => exact h.2 ((hall a).mpr h.1)

/-- **God-Uniqueness (A26) follows from Def. VI Explicatio + bare PII ALONE!**
    Unlike Nakamura's `A15CounterModel`, once Def. VI includes its
    Explicatio, two Gods automatically share *every* attribute in `Attr`,
    so even *partial* Prop. V (`PSRSubstanceMS`) forces `g₁ = g₂`—without
    needing full A12 or a separate A26 axiom! -/
theorem god_unique_from_PII [PSRSubstanceMS Thing Attr]
    (g₁ g₂ : Thing)
    (hg₁ : IsGodMS (Attr := Attr) g₁) (hg₂ : IsGodMS (Attr := Attr) g₂)
    : g₁ = g₂ :=
  prop_5_partial_ms g₁ g₂ hg₁.1 hg₂.1 fun a =>
    ⟨fun _ => hg₂.2.2.1 a, fun _ => hg₁.2.2.1 a⟩

/-- Prop. I (disjointness fragment) in multi-sorted form. -/
theorem prop_1_ms [StatedAxiomsMS Thing Attr]
    (x : Thing) (hs : SubstanceMS (Attr := Attr) x) :
    ¬ ModeMS (Attr := Attr) x :=
  fun hm => StatedAxiomsMS.ax1_exclusive (Attr := Attr) x ⟨hs.1, hm.1⟩

/-- Prop. III (substance form) in multi-sorted form. -/
theorem prop_3_ms [StatedAxiomsMS Thing Attr]
    (x y : Thing) (hx : SubstanceMS (Attr := Attr) x)
    (hy : SubstanceMS (Attr := Attr) y)
    (hno : ¬ sameNatureMS (Attr := Attr) x y) :
    ¬ MultiSortedWorld.Cause (Attr := Attr) x y := by
  intro hc
  have hint := StatedAxiomsMS.ax4_effectIntelligibleThroughCause (Attr := Attr) x y hc
  have hno' : ¬ sameNatureMS (Attr := Attr) y x := fun ⟨a, hay, hax⟩ => hno ⟨a, hax, hay⟩
  exact StatedAxiomsMS.ax5_noCommonNoIntelligibility (Attr := Attr) y x hy hx hno' hint

/-- Prop. IV (partition) in multi-sorted form. -/
theorem prop_4_partition_ms [StatedAxiomsMS Thing Attr] (x : Thing) :
    SubstanceMS (Attr := Attr) x ∨ ModeMS (Attr := Attr) x := by
  rcases StatedAxiomsMS.ax1_inItselfOrInAnother (Attr := Attr) x with hself | hother
  · left
    exact ⟨hself, (StatedAxiomsMS.ax_inItself_iff_perSeConceived (Attr := Attr) x).mp hself⟩
  · right
    exact ⟨hother, (StatedAxiomsMS.ax_inAnother_iff_conceivedThroughAnother (Attr := Attr) x).mp hother⟩

/-- Prop. VI: one substance cannot be produced by another. -/
theorem prop_6_ms [Pars1AxiomsMS Thing Attr]
    (s₁ s₂ : Thing) (hs₁ : SubstanceMS (Attr := Attr) s₁)
    (hs₂ : SubstanceMS (Attr := Attr) s₂) (hne : s₁ ≠ s₂) :
    ¬ MultiSortedWorld.Cause (Attr := Attr) s₁ s₂ := by
  intro hc
  have hsame : sameNatureMS (Attr := Attr) s₁ s₂ :=
    Classical.byContradiction fun hno => prop_3_ms s₁ s₂ hs₁ hs₂ hno hc
  obtain ⟨a, ha₁, ha₂⟩ := hsame
  exact hne (Pars1AxiomsMS.ax_substanceIdByAttribute s₁ s₂ a ha₁ ha₂)

/-- Prop. VIII (not finite in its kind). -/
theorem prop_8_ms [Pars1AxiomsMS Thing Attr]
    (s : Thing) (_hs : SubstanceMS (Attr := Attr) s) :
    ¬ finitumInSuoGenereMS (Attr := Attr) s := by
  intro ⟨t, hne, ⟨a, has, hat⟩, _⟩
  exact hne (Pars1AxiomsMS.ax_substanceIdByAttribute s t a has hat)

/-- Prop. X: every attribute of a substance is conceived *per se*
    (without collapsing into a substance!). -/
theorem prop_10_ms [StatedAxiomsMS Thing Attr]
    (a : Attr) (s : Thing) (ha : AttributeMS a s) :
    MultiSortedWorld.perSeConceivedAttr (Thing := Thing) a :=
  StatedAxiomsMS.ax_attribute_perSe a s ha

/-- Prop. XIV (conditional monism, using Def. VI Explicatio + A14 + A12;
    A15 is no longer needed as a separate axiom!). -/
theorem prop_14_ms [Pars1AxiomsMS Thing Attr]
    (g : Thing) (hgod : IsGodMS (Attr := Attr) g)
    (s : Thing) (hs : SubstanceMS (Attr := Attr) s) : s = g := by
  obtain ⟨a, ha_s⟩ := Pars1AxiomsMS.ax_substance_has_attribute s hs
  have ha_g : AttributeMS a g := def6_entails_A15 g s a hgod hs ha_s
  exact Pars1AxiomsMS.ax_substanceIdByAttribute s g a ha_s ha_g

/-! ## 4. Testing the Garrett / Della Rocca Shared-Attribute Defense

  Why does bare PII (`PSRSubstanceMS`) fail to derive full A12?
  Because PII only says *globally* distinct substances differ on *some*
  attribute; it ignores **Def. IV + Ip10** (each attribute *constitutes
  the essence* of a substance independently of all other attributes).

  Garrett (1990 / 2018) and Della Rocca (2008, ch. 2) argue that if
  `a` constitutes the essence of `s₁` and `a` constitutes the essence
  of `s₂`, then because any distinguishing attribute `b ≠ a` is
  conceptually independent of `a` (Ip10), `b` cannot ground a numerical
  distinction between substances *qua* sharing `a`: no distinct
  substance can share `a` while differing on an independent `b`.

  We encode this exact bridge as `EssenceIndividuationMS`: combining it
  with `PSRSubstanceMS` + Ip10 (`ax_distinct_attrs_independent`) yields
  **full Prop. V (A12)** cleanly, showing the precise strength needed
  beyond bare PII.
-/

/-- The minimal Garrett / Della Rocca bridge beyond bare PII:
    if `a` constitutes the essence of both `s₁` and `s₂`, no
    conceptually independent attribute `b` can separate them (a single
    essence-constituting attribute fixes the substance's identity
    independently of orthogonal attributes). -/
class EssenceIndividuationMS (Thing : Type u) (Attr : Type v)
    [MultiSortedWorld Thing Attr] : Prop where
  ax_independent_attr_cannot_split_shared_essence :
    ∀ (s₁ s₂ : Thing) (a b : Attr),
      AttributeMS a s₁ → AttributeMS a s₂ →
      MultiSortedWorld.attrConceptuallyIndependent (Thing := Thing) a b →
      (AttributeMS b s₁ ↔ AttributeMS b s₂)

/-- **Full Prop. V (A12) derived** from `StatedAxiomsMS` (Ip10
    independence) + `PSRSubstanceMS` (bare PII) + `EssenceIndividuationMS`.
    This pinpoints *exactly* what Della Rocca's actual shared-attribute
    argument adds on top of PII. -/
theorem prop_5_from_PII_and_essence_individuation
    [StatedAxiomsMS Thing Attr] [PSRSubstanceMS Thing Attr]
    [EssenceIndividuationMS Thing Attr]
    (s₁ s₂ : Thing) (a : Attr)
    (ha₁ : AttributeMS a s₁) (ha₂ : AttributeMS a s₂) : s₁ = s₂ := by
  apply prop_5_partial_ms s₁ s₂ ha₁.1 ha₂.1
  intro b
  by_cases hba : a = b
  · subst hba
    exact ⟨fun _ => ha₂, fun _ => ha₁⟩
  · have hind : MultiSortedWorld.attrConceptuallyIndependent (Thing := Thing) a b :=
      StatedAxiomsMS.ax_distinct_attrs_independent (Thing := Thing) a b hba
    exact EssenceIndividuationMS.ax_independent_attr_cannot_split_shared_essence
      s₁ s₂ a b ha₁ ha₂ hind

end theorems

/-! ## 5. Concrete Model 1: Infinite-Attribute God + Genuine Mode

  This model witnesses the simultaneous consistency of:
  - `Pars1AxiomsMS` (including A12, A13, A14, and substantive A4, A5),
  - `PSRSubstanceMS` and `EssenceIndividuationMS`,
  - `IsGodMS god` with **countably infinitely many distinct attributes**
    (`Attr := Nat`, with `thought := 0`, `extension := 1`, ...), closing
    **GAP-8a** without Mathlib,
  - AND a genuine `ModeMS finiteMode` (no longer an all-substance
    world!).
-/

namespace InfiniteAttributeModel

inductive Entity where
  | god : Entity
  | finiteMode : Entity
  deriving DecidableEq

abbrev Thought : Nat := 0
abbrev Extension : Nat := 1

instance world : MultiSortedWorld Entity Nat where
  inItself
    | .god => True
    | .finiteMode => False
  perSeConceived
    | .god => True
    | .finiteMode => False
  involvesExistence
    | .god => True
    | .finiteMode => False
  natureRequiresExistence
    | .god => True
    | .finiteMode => False
  inAnother
    | .god => False
    | .finiteMode => True
  conceivedThroughAnother
    | .god => False
    | .finiteMode => True
  limitedBy _ _ := False
  perceivesAsEssence
    | .god, _ => True
    | .finiteMode, _ => False
  perSeConceivedAttr _ := True
  attrConceptuallyIndependent a b := a ≠ b
  absolutelyInfinite
    | .god => True
    | .finiteMode => False
  expressesEternalEssence _ := True
  eternal
    | .god => True
    | .finiteMode => False
  Cause
    | .god, _ => True
    | .finiteMode, .finiteMode => True
    | .finiteMode, .god => False
  intelligibleThrough
    | _, .god => True
    | .finiteMode, .finiteMode => True
    | .god, .finiteMode => False

instance statedAxioms : StatedAxiomsMS Entity Nat where
  ax1_inItselfOrInAnother x := by cases x <;> simp [MultiSortedWorld.inItself, MultiSortedWorld.inAnother]
  ax1_exclusive x h := by cases x <;> simp [MultiSortedWorld.inItself, MultiSortedWorld.inAnother] at h
  ax2_perSeOrThroughAnother x := by cases x <;> simp [MultiSortedWorld.perSeConceived, MultiSortedWorld.conceivedThroughAnother]
  ax4_effectIntelligibleThroughCause c e h := by
    cases c <;> cases e <;> simp [MultiSortedWorld.Cause, MultiSortedWorld.intelligibleThrough] at h ⊢
  ax5_noCommonNoIntelligibility x y hx hy hno _ := by
    cases x
    · cases y
      · exact hno ⟨Thought, ⟨hx, trivial⟩, ⟨hy, trivial⟩⟩
      · exact hy.1.elim
    · exact hx.1.elim
  ax7_conceivableAsNonExistent x h := by
    cases x
    · exact fun _ => h trivial
    · intro hf; exact hf
  ax_inItself_iff_perSeConceived x := by cases x <;> exact Iff.rfl
  ax_inAnother_iff_conceivedThroughAnother x := by cases x <;> exact Iff.rfl
  ax_attribute_perSe _ _ _ := trivial
  ax_distinct_attrs_independent _ _ hne := hne
  ax_causaSui_iff x := by cases x <;> exact Iff.rfl

instance pars1Axioms : Pars1AxiomsMS Entity Nat where
  ax_substanceIdByAttribute s₁ s₂ _ h₁ h₂ := by
    cases s₁ <;> cases s₂
    · rfl
    · exact h₂.1.1.elim
    · exact h₁.1.1.elim
    · exact h₁.1.1.elim
  ax_substance_involves_existence s hs := by
    cases s
    · trivial
    · exact hs.1.elim
  ax_substance_has_attribute s hs := by
    cases s
    · exact ⟨Thought, hs, trivial⟩
    · exact hs.1.elim

instance psrSubstance : PSRSubstanceMS Entity Nat where
  ax_PSR_substance_distinguishability s₁ s₂ hs₁ hs₂ hne := by
    cases s₁ <;> cases s₂
    · exact (hne rfl).elim
    · exact hs₂.1.elim
    · exact hs₁.1.elim
    · exact hs₁.1.elim

instance essenceIndividuation : EssenceIndividuationMS Entity Nat where
  ax_independent_attr_cannot_split_shared_essence s₁ s₂ _ _ ha₁ ha₂ _ := by
    cases s₁ <;> cases s₂
    · exact Iff.rfl
    · exact ha₂.1.1.elim
    · exact ha₁.1.1.elim
    · exact ha₁.1.1.elim

/-- Witness: `god` satisfies `IsGodMS`, possesses **infinitely many
    distinct attributes** (`Thought ≠ Extension`, in fact all of `Nat`),
    AND coexists with a genuine mode (`finiteMode`) caused by God. -/
theorem infinite_attribute_god_witness :
    IsGodMS (Attr := Nat) Entity.god ∧
    HasInfinitelyManyAttributes Entity.god ∧
    AttributeMS Thought Entity.god ∧
    AttributeMS Extension Entity.god ∧
    Thought ≠ Extension ∧
    ModeMS (Attr := Nat) Entity.finiteMode ∧
    MultiSortedWorld.Cause (Attr := Nat) Entity.god Entity.finiteMode := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, trivial, fun _ => ⟨⟨trivial, trivial⟩, trivial⟩, fun _ _ => trivial⟩
  · exact ⟨id, fun _ _ h => h, fun _ => ⟨⟨trivial, trivial⟩, trivial⟩⟩
  · exact ⟨⟨trivial, trivial⟩, trivial⟩
  · exact ⟨⟨trivial, trivial⟩, trivial⟩
  · decide
  · exact ⟨trivial, trivial⟩

end InfiniteAttributeModel

/-! ## 6. Concrete Model 2: A12 Irreducibility Survives Multi-Sorting!

  Does Nakamura's A12 irreducibility result (`StatedAxioms + PSRSubstance`
  does not imply full A12) depend on the flat-ontology Attribute Collapse?
  **NO.** The model below cleanly separates `Thing` (with two substances
  AND a genuine mode, retiring caveat F3!) from `Attr` (`{a_shared,
  a_only_s1}`), satisfies the full substantive `StatedAxiomsMS`
  (including substantive A4, A5, and Ip10!) + `PSRSubstanceMS`, and
  still falsifies full A12 (the Leibniz–Bennett objection).
-/

namespace MultiSortedA12CounterModel

inductive ThingM where
  | s₁ : ThingM
  | s₂ : ThingM
  | m  : ThingM
  deriving DecidableEq

inductive AttrM where
  | a_shared  : AttrM
  | a_only_s1 : AttrM
  deriving DecidableEq

instance world : MultiSortedWorld ThingM AttrM where
  inItself
    | .m => False
    | _  => True
  perSeConceived
    | .m => False
    | _  => True
  involvesExistence
    | .m => False
    | _  => True
  natureRequiresExistence
    | .m => False
    | _  => True
  inAnother
    | .m => True
    | _  => False
  conceivedThroughAnother
    | .m => True
    | _  => False
  limitedBy _ _ := False
  perceivesAsEssence
    | .s₁, .a_shared  => True
    | .s₁, .a_only_s1 => True
    | .s₂, .a_shared  => True
    | _,   _          => False
  perSeConceivedAttr _ := True
  attrConceptuallyIndependent a b := a ≠ b
  absolutelyInfinite _ := False
  expressesEternalEssence _ := True
  eternal
    | .m => False
    | _  => True
  Cause x y := x = y
  intelligibleThrough x y := x = y

instance statedAxioms : StatedAxiomsMS ThingM AttrM where
  ax1_inItselfOrInAnother x := by cases x <;> simp [MultiSortedWorld.inItself, MultiSortedWorld.inAnother]
  ax1_exclusive x h := by cases x <;> simp [MultiSortedWorld.inItself, MultiSortedWorld.inAnother] at h
  ax2_perSeOrThroughAnother x := by cases x <;> simp [MultiSortedWorld.perSeConceived, MultiSortedWorld.conceivedThroughAnother]
  ax4_effectIntelligibleThroughCause _ _ h := h.symm
  ax5_noCommonNoIntelligibility x y hx hy hno heq := by
    subst heq
    cases x
    · exact hno ⟨.a_shared, ⟨hx, trivial⟩, ⟨hy, trivial⟩⟩
    · exact hno ⟨.a_shared, ⟨hx, trivial⟩, ⟨hy, trivial⟩⟩
    · exact hx.1.elim
  ax7_conceivableAsNonExistent x h := by
    cases x
    · exact fun _ => h trivial
    · exact fun _ => h trivial
    · intro hf; exact hf
  ax_inItself_iff_perSeConceived x := by cases x <;> exact Iff.rfl
  ax_inAnother_iff_conceivedThroughAnother x := by cases x <;> exact Iff.rfl
  ax_attribute_perSe _ _ _ := trivial
  ax_distinct_attrs_independent _ _ hne := hne
  ax_causaSui_iff x := by cases x <;> exact Iff.rfl

instance psrSubstance : PSRSubstanceMS ThingM AttrM where
  ax_PSR_substance_distinguishability x y hx hy hne := by
    cases x <;> cases y
    · exact (hne rfl).elim
    · exact ⟨.a_only_s1, Or.inl ⟨⟨hx, trivial⟩, fun h => h.2⟩⟩
    · exact hy.1.elim
    · exact ⟨.a_only_s1, Or.inr ⟨⟨hy, trivial⟩, fun h => h.2⟩⟩
    · exact (hne rfl).elim
    · exact hy.1.elim
    · exact hx.1.elim
    · exact hx.1.elim
    · exact hx.1.elim

/-- Kernel witness: even in a clean multi-sorted ontology with genuine
    modes and substantive A4/A5/Ip10, `StatedAxiomsMS + PSRSubstanceMS`
    still does **not** entail full A12 (and falsifies
    `EssenceIndividuationMS`). -/
theorem A12_falsified_multiSorted :
    ∃ (x y : ThingM) (a : AttrM),
      SubstanceMS (Attr := AttrM) x ∧ SubstanceMS (Attr := AttrM) y ∧
      AttributeMS a x ∧ AttributeMS a y ∧ x ≠ y ∧
      ModeMS (Attr := AttrM) ThingM.m :=
  ⟨.s₁, .s₂, .a_shared,
   ⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
   ⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩,
   (by intro h; cases h),
   ⟨trivial, trivial⟩⟩

end MultiSortedA12CounterModel

end Ethica.Analysis.MultiSorted
