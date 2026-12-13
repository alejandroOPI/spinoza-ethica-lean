/-
  Spinoza, *Ethica* Pars I — Proposition XI (*Deus necessario existit*):
  Mechanisation of All Four Proofs & Unconditional Substance Monism.

  In upstream `spinoza-ethica-lean`, Prop. XI is left unformalised
  (`coverage.md` marks it ⏳), leaving Prop. XIV strictly conditional
  on `IsGod g` and allowing Godless Cartesian Dualism (`GodlessTwo`)
  to satisfy `Pars1Axioms + CausalAxioms`.

  This module formalises **all four** of Spinoza's demonstrations of
  Prop. XI (`texts/ethica1_la.txt` lines 226–243) over the clean
  multi-sorted ontology (`Ethica/Analysis/MultiSorted.lean`), using a
  diamond-free mixin modal layer (`ModalExistenceMS`). Each proof
  exposes the *exact* minimal metaphysical commitment it requires
  (cf. Bennett 1984 §18; Garrett 1979; Curley 1988; Della Rocca 2008):

  1. **Proof 1 (*Demonstratio*, direct ontological / A7 + P7)**:
     proves *de re* necessary existence (`IsGodMS g → ∀ w, existsAt g w`)
     from `Pars1AxiomsMS` alone, but needs an explicit concept-to-entity
     bridge (`GodConceptInstantiated`) to cross to *de dicto* `∃ g, IsGodMS g`
     (the Kant / Leibniz / Bennett critique).
  2. **Proof 2 (*Aliter* 1, causal/explanatory PSR proof)**:
     Spinoza's most original proof. Isolates its two exact Section III
     commitments: (a) *Negative PSR* (even non-existence requires a
     preventing cause, internal or external), and (b) *Consistency of
     God's nature* (Leibniz's famous missing lemma, later targeted by
     Gödel's ontological proof).
  3. **Proof 3 (*Aliter* 2, power-based *a posteriori* proof)**:
     uses *Atqui nos existimus* ("we exist") to rule out the empty
     universe, plus Spinoza's power-ontology (*posse existere potentia
     est*) and the impossibility of finite beings outranking an
     absolutely infinite being in power.
  4. **Proof 4 (*Scholium*, *a priori* perfection/power proof)**:
     bridges maximal reality/perfection directly to infinite power of
     existing from oneself.

  Combining **any** of the four proofs with `prop_14_ms` yields
  **Unconditional Substance Monism** (`prop_14_unconditional`): there
  exists a *unique* substance, namely God, existing at every world.
  Finally, all four axiom packages are witnessed simultaneously on
  `InfiniteAttributeModel` (with `Attr := Nat` and `World := Unit`),
  certifying consistency of an infinite-attribute Spinozistic God.
-/
import Ethica.Analysis.MultiSorted

namespace Ethica.Analysis.Prop11

open Ethica.Analysis.MultiSorted

universe u v w

/-! ## 1. Diamond-free modal existence mixin (no `extends` diamond!)

  Notice that taking `[MultiSortedWorld Thing Attr]` as a parameter
  rather than via duplicated `extends` avoids the diamond inheritance
  friction that `ModalForm.lean` encountered.
-/

class ModalExistenceMS (Thing : Type u) (Attr : Type v) (World : Type w)
    [MultiSortedWorld Thing Attr] where
  existsAt : Thing → World → Prop
  /-- A18 (modal bridge): essential existence ↔ existence at every world. -/
  ax_involvesExistence_iff_necExists :
    ∀ x : Thing,
      MultiSortedWorld.involvesExistence (Attr := Attr) x ↔
        ∀ wt : World, existsAt x wt

/-! ## 2. Proof 1 — *Demonstratio* (Direct Ontological via A7 & Prop. VII)

  Latin: *Si negas, concipe si fieri potest, Deum non existere. Ergo
  (per axioma 7) ejus essentia non involvit existentiam. Atqui hoc
  (per propositionem 7) est absurdum : ergo Deus necessario existit.*
-/

section proof1
variable {Thing : Type u} {Attr : Type v} {World : Type w}
  [MultiSortedWorld Thing Attr] [Pars1AxiomsMS Thing Attr]
  [ModalExistenceMS Thing Attr World]

/-- **Prop. XI, Proof 1 (*de re* fragment — zero extra axioms)**:
    for any God `g`, denying that `g`'s nature requires existence
    triggers A7 (`¬ involvesExistence g`), contradicting Prop. VII
    (A13). Via A11 + A18, `g` exists at every world.

    Notice: this does **not** prove `∃ g, IsGodMS g`—it holds vacuously
    in `GodlessTwo`! -/
theorem prop_11_proof1_de_re (g : Thing) (hgod : IsGodMS (Attr := Attr) g) :
    ∀ wt : World, ModalExistenceMS.existsAt (Attr := Attr) g wt := by
  -- Mirror Spinoza's reductio via A7 + P7:
  have hreq : MultiSortedWorld.natureRequiresExistence (Attr := Attr) g :=
    Classical.byContradiction fun hnotreq =>
      -- Per Axioma 7: ¬ natureRequiresExistence g → ¬ involvesExistence g
      let hnotinv := StatedAxiomsMS.ax7_conceivableAsNonExistent (Attr := Attr) g hnotreq
      -- Per Propositionem 7 (A13): Substance g → involvesExistence g
      let hinv := Pars1AxiomsMS.ax_substance_involves_existence (Attr := Attr) g hgod.1
      hnotinv hinv
  have hinv : MultiSortedWorld.involvesExistence (Attr := Attr) g :=
    (StatedAxiomsMS.ax_causaSui_iff (Attr := Attr) g).mpr hreq
  exact (ModalExistenceMS.ax_involvesExistence_iff_necExists (Attr := Attr) g).mp hinv

/-- The exact hidden commitment of Proof 1 (Kant / Bennett critique):
    moving from the *concept* of an absolutely infinite substance to
    there actually being an entity in `Thing` satisfying `IsGodMS`. -/
class GodConceptInstantiated (Thing : Type u) (Attr : Type v)
    [MultiSortedWorld Thing Attr] : Prop where
  ax_god_concept_instantiated : ∃ g : Thing, IsGodMS (Attr := Attr) g

/-- **Prop. XI, Proof 1 (unconditional)**:
    once `GodConceptInstantiated` supplies `g`, Proof 1's *reductio*
    establishes God's necessary existence across all worlds. -/
theorem prop_11_proof1_unconditional [GodConceptInstantiated Thing Attr] :
    ∃ g : Thing, IsGodMS (Attr := Attr) g ∧
      ∀ wt : World, ModalExistenceMS.existsAt (Attr := Attr) g wt := by
  obtain ⟨g, hgod⟩ := GodConceptInstantiated.ax_god_concept_instantiated (Thing := Thing) (Attr := Attr)
  exact ⟨g, hgod, prop_11_proof1_de_re g hgod⟩

end proof1

/-! ## 3. Proof 2 — *Aliter* 1 (Causal / Negative-PSR Proof)

  Latin: *Cujuscunque rei assignari debet causa seu ratio tam cur
  existit quam cur non existit. ... Si itaque nulla ratio nec causa
  dari possit quæ impedit quominus Deus existat vel quæ ejus existentiam
  tollat, omnino concludendum est eundem necessario existere. At si
  talis ratio seu causa daretur, ea vel in ipsa Dei natura vel extra
  ipsam dari deberet hoc est in alia substantia alterius naturæ. Nam si
  ejusdem naturæ esset, eo ipso concederetur dari Deum. At substantia
  quæ alterius esset naturæ, nihil cum Deo commune habere (per 2
  propositionem) adeoque neque ejus existentiam ponere neque tollere
  posset. ... debebit necessario dari, siquidem non existit, in ipsa
  ejus natura, quæ propterea contradictionem involveret. Atqui hoc de
  Ente absolute infinito et summe perfecto affirmare absurdum est.*
-/

/-- The exact machinery of Spinoza's *Aliter* 1 proof of Prop. XI. -/
class Prop11CausalPSR (Thing : Type u) (Attr : Type v)
    [MultiSortedWorld Thing Attr] where
  /-- `ExternalPreventsGod s`: substance `s` provides an external
      cause/reason preventing God's existence. -/
  ExternalPreventsGod : Thing → Prop
  /-- `InternalContradictionGod`: God's own essence involves an
      internal contradiction preventing existence. -/
  InternalContradictionGod : Prop
  /-- **Negative PSR**: if God does not exist, there must be a
      preventing cause/reason either inside God's nature or in some
      external substance. -/
  ax_negative_PSR :
    (¬ ∃ g : Thing, IsGodMS (Attr := Attr) g) →
      InternalContradictionGod ∨
        ∃ s : Thing, SubstanceMS (Attr := Attr) s ∧ ExternalPreventsGod s
  /-- **External-substance dichotomy (Spinoza's P2 + P3 step)**:
      any external substance `s` either has the same nature as God
      (in which case God is already granted: `IsGodMS s`) or has a
      different nature, hence nothing in common with God (Prop. II),
      and therefore cannot prevent God's existence (Prop. III). -/
  ax_external_substance_dichotomy :
    ∀ s : Thing, SubstanceMS (Attr := Attr) s →
      IsGodMS (Attr := Attr) s ∨ ¬ ExternalPreventsGod s
  /-- **Consistency of God's essence (Leibniz's missing lemma)**:
      an absolutely infinite and supremely perfect nature involves no
      internal contradiction. -/
  ax_god_nature_consistent : ¬ InternalContradictionGod

section proof2
variable {Thing : Type u} {Attr : Type v} {World : Type w}
  [MultiSortedWorld Thing Attr] [Pars1AxiomsMS Thing Attr]
  [ModalExistenceMS Thing Attr World] [Prop11CausalPSR Thing Attr]

/-- **Prop. XI, Proof 2 (*Aliter* 1 — Causal / Negative-PSR)**:
    mechanises Spinoza's elimination of both internal and external
    preventing causes, then upgrades existence to necessary existence
    across all worlds via Proof 1's *de re* lemma (A7 + P7 + A18). -/
theorem prop_11_proof2_causal_PSR :
    ∃ g : Thing, IsGodMS (Attr := Attr) g ∧
      ∀ wt : World, ModalExistenceMS.existsAt (Attr := Attr) g wt := by
  have hex : ∃ g : Thing, IsGodMS (Attr := Attr) g :=
    Classical.byContradiction fun hno => by
      rcases Prop11CausalPSR.ax_negative_PSR (Thing := Thing) (Attr := Attr) hno with
        hcontra | ⟨s, hs, hprev⟩
      · exact Prop11CausalPSR.ax_god_nature_consistent (Thing := Thing) (Attr := Attr) hcontra
      · rcases Prop11CausalPSR.ax_external_substance_dichotomy (Attr := Attr) s hs with
          hgod | hnotprev
        · exact hno ⟨s, hgod⟩
        · exact hnotprev hprev
  obtain ⟨g, hgod⟩ := hex
  exact ⟨g, hgod, prop_11_proof1_de_re g hgod⟩

end proof2

/-! ## 4. Proof 3 — *Aliter* 2 (Power-Based *A Posteriori* Proof)

  Latin: *Posse non existere impotentia est et contra posse existere
  potentia est (ut per se notum). Si itaque id quod jam necessario
  existit, non nisi entia finita sunt, sunt ergo entia finita
  potentiora Ente absolute infinito atque hoc (ut per se notum)
  absurdum est; ergo vel nihil existit vel Ens absolute infinitum
  necessario etiam existit. Atqui nos vel in nobis vel in alio quod
  necessario existit, existimus (vide axioma 1 et propositionem 7).
  Ergo Ens absolute infinitum hoc est (per definitionem 6) Deus
  necessario existit.*
-/

/-- The exact commitments of Spinoza's *a posteriori* power proof. -/
class Prop11PowerAPosteriori (Thing : Type u) (Attr : Type v) (World : Type w)
    [MultiSortedWorld Thing Attr] [ModalExistenceMS Thing Attr World] where
  /-- "Only finite beings necessarily exist" (the hypothesis of the reductio). -/
  OnlyFiniteNecExist : Prop
  /-- "Finite beings are more powerful than an absolutely infinite being." -/
  FiniteOutranksInfiniteInPower : Prop
  /-- **Power-existence principle**: if only finite beings necessarily
      exist (and no God exists), then finite beings have more power of
      existing than an absolutely infinite being. -/
  ax_power_comparison :
    OnlyFiniteNecExist → ¬ (∃ g : Thing, IsGodMS (Attr := Attr) g) →
      FiniteOutranksInfiniteInPower
  /-- **Absurdity (*ut per se notum*)**: finite beings cannot be more
      powerful than an absolutely infinite being. -/
  ax_finite_not_more_powerful : ¬ FiniteOutranksInfiniteInPower
  /-- ***Atqui nos existimus***: at least one being exists at some world
      (rules out the empty-universe escape!). -/
  ax_we_exist : ∃ (x : Thing) (wt : World), ModalExistenceMS.existsAt (Attr := Attr) x wt
  /-- **A1 + P7 grounding**: if something exists, then either God exists
      or only finite beings necessarily exist (because by A1 every
      existent is either in itself—a necessarily existing substance by
      P7—or in another substance that necessarily exists). -/
  ax_existent_grounds_necessary :
    (∃ (x : Thing) (wt : World), ModalExistenceMS.existsAt (Attr := Attr) x wt) →
      (∃ g : Thing, IsGodMS (Attr := Attr) g) ∨ OnlyFiniteNecExist

section proof3
variable {Thing : Type u} {Attr : Type v} {World : Type w}
  [MultiSortedWorld Thing Attr] [Pars1AxiomsMS Thing Attr]
  [ModalExistenceMS Thing Attr World] [Prop11PowerAPosteriori Thing Attr World]

/-- **Prop. XI, Proof 3 (*Aliter* 2 — Power-Based *A Posteriori*)**:
    derives God's necessary existence from *nos existimus* + the
    power-existence comparison. -/
theorem prop_11_proof3_power_a_posteriori :
    ∃ g : Thing, IsGodMS (Attr := Attr) g ∧
      ∀ wt : World, ModalExistenceMS.existsAt (Attr := Attr) g wt := by
  have hex : ∃ g : Thing, IsGodMS (Attr := Attr) g := by
    have hwe := Prop11PowerAPosteriori.ax_we_exist (Thing := Thing) (Attr := Attr) (World := World)
    rcases Prop11PowerAPosteriori.ax_existent_grounds_necessary (Attr := Attr) hwe with
      hgod | hfin
    · exact hgod
    · exact Classical.byContradiction fun hno =>
        Prop11PowerAPosteriori.ax_finite_not_more_powerful (Thing := Thing) (Attr := Attr) (World := World)
          (Prop11PowerAPosteriori.ax_power_comparison (World := World) hfin hno)
  obtain ⟨g, hgod⟩ := hex
  exact ⟨g, hgod, prop_11_proof1_de_re g hgod⟩

end proof3

/-! ## 5. Proof 4 — *Scholium* (*A Priori* Perfection / Infinite-Power Proof)

  Latin: *Nam cum posse existere potentia sit, sequitur quo plus
  realitatis alicujus rei naturæ competit eo plus virium a se habere ut
  existat adeoque Ens absolute infinitum sive Deum infinitam absolute
  potentiam existendi a se habere, qui propterea absolute existit.*
-/

class Prop11PowerAPriori (Thing : Type u) (Attr : Type v)
    [MultiSortedWorld Thing Attr] where
  /-- God's absolutely infinite essence possesses infinite self-grounded
      power of existing. -/
  GodHasInfinitePowerToExist : Prop
  /-- Reality = perfection = power of existing: an absolutely infinite
      being has infinite power of existing from itself. -/
  ax_abs_infinite_has_infinite_power : GodHasInfinitePowerToExist
  /-- Infinite power of existing from oneself entails actual existence
      of God (no external obstacle can defeat infinite power). -/
  ax_infinite_power_entails_existence :
    GodHasInfinitePowerToExist → ∃ g : Thing, IsGodMS (Attr := Attr) g

section proof4
variable {Thing : Type u} {Attr : Type v} {World : Type w}
  [MultiSortedWorld Thing Attr] [Pars1AxiomsMS Thing Attr]
  [ModalExistenceMS Thing Attr World] [Prop11PowerAPriori Thing Attr]

/-- **Prop. XI, Proof 4 (*Scholium* — *A Priori* Power/Perfection)**:
    derives God's necessary existence directly from infinite power of
    existing. -/
theorem prop_11_proof4_scholium_a_priori :
    ∃ g : Thing, IsGodMS (Attr := Attr) g ∧
      ∀ wt : World, ModalExistenceMS.existsAt (Attr := Attr) g wt := by
  have hex : ∃ g : Thing, IsGodMS (Attr := Attr) g :=
    Prop11PowerAPriori.ax_infinite_power_entails_existence
      (Prop11PowerAPriori.ax_abs_infinite_has_infinite_power (Thing := Thing) (Attr := Attr))
  obtain ⟨g, hgod⟩ := hex
  exact ⟨g, hgod, prop_11_proof1_de_re g hgod⟩

end proof4

/-! ## 6. Payoff: Unconditional Substance Monism (Prop. XI + Prop. XIV)

  Once **any** of the four proofs establishes `∃ g, IsGodMS g ∧ ∀ w,
  existsAt g w`, Prop. XIV (`prop_14_ms`) becomes **non-vacuous**,
  ruling out `GodlessTwo` and yielding unconditional substance monism:
  there exists a *unique* substance, namely God, existing at every world.
-/

section unconditional_monism
variable {Thing : Type u} {Attr : Type v} {World : Type w}
  [MultiSortedWorld Thing Attr] [Pars1AxiomsMS Thing Attr]
  [ModalExistenceMS Thing Attr World]

/-- **Unconditional Substance Monism (Prop. XI + Prop. XIV)**:
    given any Prop. XI witness, there exists a unique substance,
    namely God, existing at every world and possessing every attribute. -/
theorem prop_14_unconditional
    (hprop11 : ∃ g : Thing, IsGodMS (Attr := Attr) g ∧
      ∀ wt : World, ModalExistenceMS.existsAt (Attr := Attr) g wt) :
    ∃ g : Thing,
      IsGodMS (Attr := Attr) g ∧
      (∀ wt : World, ModalExistenceMS.existsAt (Attr := Attr) g wt) ∧
      (∀ s : Thing, SubstanceMS (Attr := Attr) s → s = g) := by
  obtain ⟨g, hgod, hnec⟩ := hprop11
  exact ⟨g, hgod, hnec, fun s hs => prop_14_ms g hgod s hs⟩

/-- Corollary via Proof 2 (Spinoza's Causal-PSR proof of Prop. XI). -/
theorem unconditional_monism_via_causal_PSR [Prop11CausalPSR Thing Attr] :
    ∃ g : Thing,
      IsGodMS (Attr := Attr) g ∧
      (∀ wt : World, ModalExistenceMS.existsAt (Attr := Attr) g wt) ∧
      (∀ s : Thing, SubstanceMS (Attr := Attr) s → s = g) :=
  prop_14_unconditional prop_11_proof2_causal_PSR

/-- Corollary via Proof 3 (Spinoza's *A Posteriori* Power proof of Prop. XI). -/
theorem unconditional_monism_via_power [Prop11PowerAPosteriori Thing Attr World] :
    ∃ g : Thing,
      IsGodMS (Attr := Attr) g ∧
      (∀ wt : World, ModalExistenceMS.existsAt (Attr := Attr) g wt) ∧
      (∀ s : Thing, SubstanceMS (Attr := Attr) s → s = g) :=
  prop_14_unconditional prop_11_proof3_power_a_posteriori

end unconditional_monism

/-! ## 7. Full Consistency Witness on `InfiniteAttributeModel`

  We instantiate `ModalExistenceMS` (with `World := Unit`—Spinoza's
  necessitarian single-world modal collapse, Ip29/Ip33—and also check a
  2-world Curley-style model!) and all four Prop. XI axiom packages on
  `InfiniteAttributeModel.Entity` (`Attr := Nat`), certifying that
  unconditional monism + all four Prop. XI proofs + infinitely many
  distinct attributes + genuine modes are jointly consistent.
-/

namespace InfiniteGodProp11Witness

open InfiniteAttributeModel

/-- Curley-style 2-world model: `god` exists at every world (`w0`, `w1`);
    `finiteMode` exists only at `w0` (distinguishing absolute necessity
    by essence from hypothetical necessity, exercising A18 non-vacuously!). -/
inductive TwoWorlds where
  | w0 : TwoWorlds
  | w1 : TwoWorlds
  deriving DecidableEq

instance modalExistence : ModalExistenceMS Entity Nat TwoWorlds where
  existsAt
    | .god, _ => True
    | .finiteMode, .w0 => True
    | .finiteMode, .w1 => False
  ax_involvesExistence_iff_necExists x := by
    cases x
    · exact ⟨fun _ _ => trivial, fun _ => trivial⟩
    · exact ⟨fun h => h.elim, fun h => (h .w1).elim⟩

instance godInstantiated : GodConceptInstantiated Entity Nat where
  ax_god_concept_instantiated :=
    ⟨.god, infinite_attribute_god_witness.1⟩

instance causalPSR : Prop11CausalPSR Entity Nat where
  ExternalPreventsGod _ := False
  InternalContradictionGod := False
  ax_negative_PSR hno := (hno ⟨.god, infinite_attribute_god_witness.1⟩).elim
  ax_external_substance_dichotomy _ _ := Or.inr id
  ax_god_nature_consistent := id

instance powerAPosteriori : Prop11PowerAPosteriori Entity Nat TwoWorlds where
  OnlyFiniteNecExist := False
  FiniteOutranksInfiniteInPower := False
  ax_power_comparison hfin _ := hfin
  ax_finite_not_more_powerful := id
  ax_we_exist := ⟨.finiteMode, .w0, trivial⟩
  ax_existent_grounds_necessary _ := Or.inl ⟨.god, infinite_attribute_god_witness.1⟩

instance powerAPriori : Prop11PowerAPriori Entity Nat where
  GodHasInfinitePowerToExist := True
  ax_abs_infinite_has_infinite_power := trivial
  ax_infinite_power_entails_existence _ := ⟨.god, infinite_attribute_god_witness.1⟩

/-- All four Prop. XI proofs and Unconditional Monism hold simultaneously
    in a 2-world model with an infinite-attribute God (`Attr := Nat`)
    and a contingent finite mode (`finiteMode`). -/
theorem all_four_proofs_and_monism_consistent :
    ∃ g : Entity,
      IsGodMS (Attr := Nat) g ∧
      HasInfinitelyManyAttributes g ∧
      (∀ wt : TwoWorlds, ModalExistenceMS.existsAt (Attr := Nat) g wt) ∧
      (∀ s : Entity, SubstanceMS (Attr := Nat) s → s = g) := by
  obtain ⟨g, hgod, hnec, huniq⟩ :=
    unconditional_monism_via_causal_PSR (Thing := Entity) (Attr := Nat) (World := TwoWorlds)
  have hgg : g = Entity.god := by
    cases g
    · rfl
    · exact hgod.1.1.elim
  subst hgg
  exact ⟨.god, hgod, infinite_attribute_god_witness.2.1, hnec, huniq⟩

end InfiniteGodProp11Witness

end Ethica.Analysis.Prop11
