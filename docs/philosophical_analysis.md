# Philosophical & Kernel Analysis of `spinoza-ethica-lean`

> Subsequent analysis of Yuki Nakamura's Lean 4 formalisation of Spinoza's *Ethica* Pars I (`Nakammura/spinoza-ethica-lean`, arXiv:2605.02331).
>
> All formal claims below are kernel-checked in Lean 4.13.0 with **zero `sorry`**, **zero raw `axiom` declarations**, and **zero Mathlib dependencies** in:
> - `Ethica/Analysis/AttributeCollapse.lean`
> - `Ethica/Analysis/MultiSorted.lean`
> - `Ethica/Analysis/Prop11.lean`

---

## 1. Kernel Integrity Audit

The upstream repository is **genuinely kernel-verified, not hallucinated**:
- `lake build` succeeds cleanly with 0 errors and 0 warnings.
- `#print axioms` across all 30 upstream theorems confirms 0 `sorryAx`, 0 custom `axiom`, and only constructive core (plus `[propext, Classical.choice, Quot.sound]` on 3 classical-contradiction proofs).
- Auxiliary metaphysical commitments are explicitly surfaced as typeclass fields (`StatedAxioms` vs. `Pars1Axioms`) and tracked in `docs/gaps.md` and `docs/auxiliary_axioms.md`.

However, close kernel inspection reveals **five concrete technical/formal issues** in the upstream formalisation:

1. **The Attribute Collapse Theorem (`AttributeCollapse.lean`):** `Pars1Axioms` provably collapses every attribute of God to numerical identity with God (`a = g`), rendering Def. VI (*infinitis attributis*, GAP-8a) and `MultiAttribute.lean` **provably inconsistent** with `Pars1Axioms + ∃ g, IsGod g`.
2. **Godless Cartesian Dualism (`GodlessCartesian.godless_dualism_witness`):** Without Prop. XI, `Pars1Axioms + CausalAxioms` admit a 2-substance causally isolated world (`mind ≠ body`) with **no God**. Prop. XIV holds vacuously there.
3. **Hidden A13 self-dependency in `prop_7_demote_via_PSR` (`ModalForm.lean` lines 494–522):** Although the proof body does not invoke A13, its typeclass context requires `[CausalAxioms Thing]` (via `ModalCausalAxioms`), and `CausalAxioms` extends `Pars1Axioms`—which already contains A13 as a field (alongside an uncoupled diamond between `ModalCausalWorld` and `CausalWorld`'s `EthicaWorld` parents).
4. **Inert A3–A6 in `StatedAxioms` (`Axioms.lean` lines 291–298):** Four of Spinoza's seven axioms (`ax3`–`ax6`) are `: True` placeholders in `StatedAxioms`, so upstream `A12CounterModel` and `A15CounterModel` do not actually exercise causal or epistemic axioms.
5. **Reversed deductive order in Prop. IV (`Propositions.lean` lines 162–175):** `prop_4_distinguishedByAttributesOrCategory` invokes `A12` (Prop. V) inside the proof of Prop. IV, reversing Spinoza's deductive order. (Additionally, `ModalForm.lean` lines 60–80 overclaim that Lean 4's diamond-inheritance friction is "philosophical evidence" against Della Rocca's monism—a claim quietly walked back in `papers/cluster_a_irreducibility/03_formalisation.md` §3.5 and directly refuted by our diamond-free mixin `ModalExistenceMS`.)

---

## 2. The Attribute Collapse Theorem & Spinoza's **Ip10 Scholium**

In `Ethica/Analysis/AttributeCollapse.lean`, we prove without extra axioms:

```lean
theorem every_attribute_is_substance
    [EthicaWorld Thing] [StatedAxioms Thing]
    (a s : Thing) (h : Attribute a s) : Substance a

theorem god_has_at_most_one_attribute
    [EthicaWorld Thing] [Pars1Axioms Thing]
    (g : Thing) (hgod : IsGod g)
    (a₁ a₂ : Thing) (ha₁ : Attribute a₁ g) (ha₂ : Attribute a₂ g) : a₁ = a₂

theorem no_multi_attribute_god
    [EthicaWorld Thing] [Pars1Axioms Thing]
    (g : Thing) (hgod : IsGod g)
    (thought ext : Thing) (hne : thought ≠ ext)
    (ht : Attribute thought g) (he : Attribute ext g) : False
```

### Why it happens
Upstream `EthicaWorld` places substances, modes, and attributes in a **single flat sort `Thing : Type u`**. Combining:
- **A10 (Ip10):** `Attribute a s → perSeConceived a`,
- **A8 (reverse direction):** `perSeConceived a → inItself a`,
- **Def. III:** `Substance a := inItself a ∧ perSeConceived a`,

turns every attribute into a `Substance`. Then **Prop. XIV** (`prop_14_onlyGodIsSubstance`) forces every substance to equal `g`, so **`thought = g = ext`**.

### Philosophical significance: the Problem of the Attributes
Lean stumbled directly into the most famous paradox in Spinoza scholarship—one Spinoza himself explicitly flagged in **Ip10 Scholium** (`texts/ethica1_la.txt` line 220):
> *"Ex his apparet quod quamvis duo attributa realiter distincta concipiantur hoc est unum sine ope alterius, non possumus tamen inde concludere ipsa dua entia sive duas diversas substantias constituere..."*

If Thought is conceived *per se*, Extension is conceived *per se*, and "conceived *per se* = substance" (`A8`), then either Thought and Extension split into two Cartesian substances (shattering monism) or they collapse into a single undifferentiated Parmenidean dot (Hegel's "acosmism" critique).

Three classical interpretive exits exist:
1. **Subjectivism (Wolfson / Hegel's reading of ID4):** The distinction between attributes exists only in the intellect (*quod intellectus percipit*); God-in-itself is strictly undifferentiated (`a = g`).
2. **Union of Single-Attribute Substances (Gueroult):** Each attribute is a quasi-substance, and God is the integrative union of infinitely many really distinct single-attribute substances (challenging Ip12–13 indivisibility).
3. **Multi-Sorted / Aspect Realism (Curley / Shein):** Attributes are real, objective ways of constituting essence, **but belong to a different ontological sort from substances and modes (`res`)**.

---

## 3. The Multi-Sorted Cure & Re-Evaluating Bennett vs. Della Rocca

`Ethica/Analysis/MultiSorted.lean` implements the **multi-sorted / aspect-realist cure** (`MultiSortedWorld (Thing : Type u) (Attr : Type v)`), where substances and modes inhabit `Thing`, while attributes inhabit `Attr`.

### Three major consequences verified in Lean

1. **Infinite-Attribute God + Genuine Mode (`InfiniteAttributeModel`):**
   With `Entity := god | finiteMode` and `Attr := Nat` (`Thought := 0`, `Extension := 1`, and countably infinitely many distinct attributes), we construct a concrete model satisfying **all** multi-sorted `Pars1AxiomsMS` (including substantive A4, A5, Ip10, A12, A13, A14) + `IsGodMS god` + `HasInfinitelyManyAttributes god` + `ModeMS finiteMode`. This simultaneously closes **GAP-8a** (without Mathlib) and resolves the Attribute Collapse.

2. **Nakamura's A15 irreducibility dissolves under Def. VI Explicatio:**
   Spinoza's **Def. VI Explicatio** (`texts/ethica1_la.txt` line 56) states: *"whatever is absolutely infinite, to its essence pertains **everything** that expresses essence and involves no negation."* Upstream `IsGod` dropped this universal clause into an opaque primitive `absolutelyInfinite g` + `∃ a, Attribute a g`, allowing two distinct "Gods" lacking each other's attributes (`A15CounterModel`).
   Once Def. VI Explicatio (`∀ a : Attr, AttributeMS a g`) is restored in `IsGodMS`:
   - **A15 becomes a 1-line theorem** (`def6_entails_A15`), not a Section III axiom.
   - **God-uniqueness (A26) becomes a theorem of bare PII ALONE** (`god_unique_from_PII`), without needing full A12—because any two Gods share *all* attributes!

3. **Nakamura's A12 irreducibility against bare PII genuinely survives—and reveals what Garrett / Della Rocca actually add:**
   `MultiSortedA12CounterModel` (containing two substances `s₁ ≠ s₂`, a genuine mode `m`, and two attributes `a_shared ≠ a_only_s1`) satisfies the full substantive `StatedAxiomsMS` (including A4, A5, Ip10) + `PSRSubstanceMS`, while still falsifying full A12. This retires upstream caveats F1 and F3 and proves that **the Leibniz–Bennett shared-attribute objection is completely independent of the flat-ontology bug**.

   However, `PSRSubstanceMS` is merely **Leibniz's Identity of Indiscernibles (PII)** over attribute sets, whereas Garrett (1990/2018) and Della Rocca (2008, ch. 2) rely on **essence-constitution (Def. IV) + conceptual independence of attributes (Ip10)**. We isolate the exact minimal bridge (`EssenceIndividuationMS`: a conceptually independent attribute `b` cannot split two substances already sharing an essence-constituting attribute `a`) and prove `prop_5_from_PII_and_essence_individuation`:
   $$\text{StatedAxiomsMS (Ip10)} + \text{PSRSubstanceMS (PII)} + \text{EssenceIndividuationMS} \implies \text{Full Prop. V (A12)}.$$

---

## 4. Proposition XI (*Deus necessario existit*): All Four Proofs Mechanised

`Ethica/Analysis/Prop11.lean` formalises all four proofs of **Prop. XI** (`texts/ethica1_la.txt` lines 226–243) over a diamond-free modal mixin (`ModalExistenceMS`) and combines them with `prop_14_ms` to establish **Unconditional Substance Monism** (`prop_14_unconditional`: `∃ g, IsGodMS g ∧ (∀ w, existsAt g w) ∧ (∀ s, SubstanceMS s → s = g)`).

| Proof | Spinoza's Route | Lean Theorem | Exact Load-Bearing Commitment(s) | Classic Philosophical Critique |
|---|---|---|---|---|
| **Proof 1** (*Demonstratio*) | *Reductio* via A7 + Prop. VII | `prop_11_proof1_de_re`, `prop_11_proof1_unconditional` | `GodConceptInstantiated`: bridging *de re* (`IsGod g → □ exists g`) to *de dicto* (`∃ g, IsGod g`) | Kant / Bennett: A7 + P7 only proves *if* God exists, God exists necessarily; it cannot cross from concept to entity. |
| **Proof 2** (*Aliter* 1) | Causal / Negative-PSR (no internal or external preventing cause) | `prop_11_proof2_causal_PSR` | (1) `ax_negative_PSR` (non-existence needs a preventing cause); (2) `ax_god_nature_consistent` (God's essence is contradiction-free) | Leibniz: Spinoza never proved that an absolutely infinite essence (all attributes) is internally consistent (later addressed by Gödel's ontological proof). |
| **Proof 3** (*Aliter* 2) | Power-based *a posteriori* (*posse existere potentia est* + *nos existimus*) | `prop_11_proof3_power_a_posteriori` | `ax_we_exist` (*Atqui nos existimus*) + power-existence identification + finite cannot outrank infinite | Rules out the empty universe via an empirical/Cartesian datum, but equates *existence* with *power/degree of reality*. |
| **Proof 4** (*Scholium*) | *A priori* perfection / infinite power of existing | `prop_11_proof4_scholium_a_priori` | `ax_abs_infinite_has_infinite_power` + `ax_infinite_power_entails_existence` | Compresses reality = perfection = self-grounded power into existence; structurally closest to Proof 1 + Proof 2. |

### Consistency & Modality Note
In `InfiniteGodProp11Witness`, all four Prop. XI axiom packages + `Pars1AxiomsMS` + `ModalExistenceMS` are instantiated simultaneously on `InfiniteAttributeModel.Entity` with `Attr := Nat` and a 2-world frame `TwoWorlds := w0 | w1` (where `god` exists at every world and `finiteMode` exists only at `w0`).

This also sharpens a key interpretive tension in modal Spinoza scholarship:
- **Strict Necessitarianism (Garrett, Della Rocca; Ip29, Ip33):** Only one possible world exists (`World := Unit`), collapsing contingency into causal necessity.
- **Moderate Necessitarianism (Curley 1969, 1988):** Distinguishes *absolute necessity* (grounded in essence alone: God exists at `w0` and `w1`) from *hypothetical necessity* (grounded in external causes: `finiteMode` is contingent *per se*, even if necessitated within the actual causal order). Our `TwoWorlds` witness makes Curley's distinction formally checkable while exercising bridge A18 non-vacuously.
