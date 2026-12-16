-- File: scripts/lyphyser/probes/AccRecSet.agda
--
-- Probe for issue M2-10 (docs/related-work.md, "lyphyser/lean2agda: the
-- comparison"): lyphyser's tool, at fbd86b6, postulates every instance of
-- Acc.rec (Lean2Agda/Main/Translate.lean, line 246), under a TODO to
-- postulate only the instance whose motive's level is nonzero.  This file
-- takes the tool's own declaration of Acc from its output for Nat.gcd_self
-- and defines the instance whose motive is in Set, Acc:rec#nn, by pattern
-- matching.  Agda 2.8.0 refuses it: a datatype in Prop can be matched on
-- only when the target is in Prop.  So the TODO's restriction is the line
-- Agda draws; AccRecProp.agda, beside it, is the instance it accepts.
{-# OPTIONS --prop --type-in-type #-}
open Agda.Primitive

lone : Level
lone = lsuc lzero

data Acc#n {u : Level} {α : Set (lone ⊔ u)} (r : α → α → Prop) : α → Prop where
  Acc:intro#n : (x : α) → ((y : α) → r y x → Acc#n {lone ⊔ u} {α} r y) → Acc#n {lone ⊔ u} {α} r x

Acc:rec#nn :
  {u : Level} →
    {α : Set (lone ⊔ u)} →
      {r : α → α → Prop} →
        {motive : (a$ : α) → Acc#n {lone ⊔ u} {α} r a$ → Set} →
          ((x : α) →
            (h : (y : α) → r y x → Acc#n {lone ⊔ u} {α} r y) →
              ((y : α) → (a$ : r y x) → motive y (h y a$)) → motive x (Acc:intro#n {lone ⊔ u} {α} {r} x h)) →
            {a$ : α} → (t : Acc#n {lone ⊔ u} {α} r a$) → motive a$ t
Acc:rec#nn {u} {α} {r} {motive} intro {_} (Acc:intro#n x h) =
  intro x h (λ y a$ → Acc:rec#nn {u} {α} {r} {motive} intro {y} (h y a$))
