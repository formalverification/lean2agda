-- File: scripts/lyphyser/probes/AccRecProp.agda
--
-- Probe for issue M2-10 (docs/related-work.md, "lyphyser/lean2agda: the
-- comparison"): lyphyser's tool, at fbd86b6, postulates every instance of
-- Acc.rec (Lean2Agda/Main/Translate.lean, line 246), under a TODO to
-- postulate only the instance whose motive's level is nonzero.  This file
-- takes the tool's own declarations of Acc and of the instance whose motive
-- is a proposition, Acc:rec#zn, from its output for Nat.gcd_self, and
-- defines that instance by pattern matching, in the clause shape the tool
-- prints for Eq:rec#zn.  Agda 2.8.0 accepts it: matching on a datatype in
-- Prop is allowed when the target is in Prop.  AccRecSet.agda, beside it,
-- is the instance into Set, which Agda refuses.
{-# OPTIONS --prop --type-in-type #-}
open Agda.Primitive

lone : Level
lone = lsuc lzero

data Acc#n {u : Level} {α : Set (lone ⊔ u)} (r : α → α → Prop) : α → Prop where
  Acc:intro#n : (x : α) → ((y : α) → r y x → Acc#n {lone ⊔ u} {α} r y) → Acc#n {lone ⊔ u} {α} r x

Acc:rec#zn :
  {u : Level} →
    {α : Set (lone ⊔ u)} →
      {r : α → α → Prop} →
        {motive : (a$ : α) → Acc#n {lone ⊔ u} {α} r a$ → Prop} →
          ((x : α) →
            (h : (y : α) → r y x → Acc#n {lone ⊔ u} {α} r y) →
              ((y : α) → (a$ : r y x) → motive y (h y a$)) → motive x (Acc:intro#n {lone ⊔ u} {α} {r} x h)) →
            {a$ : α} → (t : Acc#n {lone ⊔ u} {α} r a$) → motive a$ t
Acc:rec#zn {u} {α} {r} {motive} intro {_} (Acc:intro#n x h) =
  intro x h (λ y a$ → Acc:rec#zn {u} {α} {r} {motive} intro {y} (h y a$))
