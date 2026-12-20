import ShuffleLattice

/-!
# `Shuffle.SemanticsB`: material shared by several files

Definitions and lemmas extracted unchanged (up to the namespace) from `ShuffleSemantics.lean`, where
they were first written. Used (directly or through other imports) by
* `ShuffleBurnside.lean`
* `ShuffleBurnside2.lean`
* `ShuffleChainBounds.lean`
* `ShuffleChains2.lean`
* `ShuffleCorrelation.lean`
* `ShuffleCorrelationTrees.lean`
* `ShuffleSemantics.lean`
-/

section

namespace Tree

/-! ### Entries of `shuffles S T` are duplicate-free, so length = cardinality -/

theorem withIdx_nodup : ∀ (i : Nat) (Vs : List (List Vertex)), (∀ V ∈ Vs, V.Nodup) →
    (withIdx i Vs).Nodup
  | _, [], _ => List.nodup_nil
  | i, V :: Vs, h => by
    rw [withIdx, List.nodup_append]
    refine ⟨nodup_map_of_inj (fun a b e => (List.cons.inj e).2) (h V List.mem_cons_self),
      withIdx_nodup (i + 1) Vs (fun W hW => h W (List.mem_cons_of_mem _ hW)), ?_⟩
    intro a ha b hb hab
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨k, w', rfl, hk⟩ := head_of_mem_withIdx hb
    cases hab; omega

/-- Vertices are listed without repetition. -/
theorem vertices_nodup : ∀ T : Tree, (vertices T).Nodup
  | node cs => by
    rw [vertices, List.nodup_cons]
    refine ⟨fun h => ne_nil_of_mem_withIdx h rfl, withIdx_nodup 0 _ ?_⟩
    intro V hV
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hV
    exact vertices_nodup c
termination_by T => T.size
decreasing_by exact size_lt_of_mem hc

end Tree
end
