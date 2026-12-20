/-!
# `Shuffle.Bounds`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleBounds.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleBounds.lean`
* `ShuffleCorrelationFull.lean`
* `ShuffleCorrelationTrees.lean`
-/

section

/-! ## 1. Finite counting toolkit -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => by simp
  | a :: l, h => by
    have h' := List.nodup_cons.mp h
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, nodup_map_of_inj hf h'.2⟩
    rintro ⟨b, hb, he⟩
    exact h'.1 (hf _ _ he ▸ hb)

end
