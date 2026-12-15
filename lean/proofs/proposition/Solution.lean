-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Graph.DeltaY.SharpThreshold

universe u

private def toSource (G : ZhouDeltaY.FiniteGraph.{u}) : DeltaY.FiniteGraph.{u} :=
  ⟨G.V, G.graph, G.finiteV⟩

private def ofSource (G : DeltaY.FiniteGraph.{u}) : ZhouDeltaY.FiniteGraph.{u} :=
  ⟨G.V, G.graph, G.finiteV⟩

private theorem graphMove_iff {A B : Type*} {strong : Bool}
    {G : SimpleGraph A} {H : SimpleGraph B} :
    ZhouDeltaY.GraphMove strong G H ↔ DeltaY.GraphMove strong G H := by
  unfold ZhouDeltaY.GraphMove DeltaY.GraphMove
  constructor
  · intro hMove
    cases hMove with
    | inl hForward =>
        cases hForward with
        | intro m =>
            exact Or.inl ⟨⟨⟨m.T.a, m.T.b, m.T.c, m.T.ab, m.T.ac, m.T.bc⟩,
              m.place, m.triangle, m.old_old, m.center⟩⟩
    | inr hReverse =>
        obtain ⟨m, hm⟩ := hReverse
        exact Or.inr ⟨⟨⟨m.T.a, m.T.b, m.T.c, m.T.ab, m.T.ac, m.T.bc⟩,
          m.place, m.center, m.old_old⟩, hm⟩
  · intro hMove
    cases hMove with
    | inl hForward =>
        cases hForward with
        | intro m =>
            exact Or.inl ⟨⟨⟨m.T.a, m.T.b, m.T.c, m.T.ab, m.T.ac, m.T.bc⟩,
              m.place, m.triangle, m.old_old, m.center⟩⟩
    | inr hReverse =>
        obtain ⟨m, hm⟩ := hReverse
        exact Or.inr ⟨⟨⟨m.T.a, m.T.b, m.T.c, m.T.ab, m.T.ac, m.T.bc⟩,
          m.place, m.center, m.old_old⟩, hm⟩

private theorem reachToSource {strong : Bool} {G H : ZhouDeltaY.FiniteGraph.{u}}
    (history : ZhouDeltaY.Reach strong G H) :
    DeltaY.SourceReach strong (toSource G) (toSource H) := by
  induction history with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.tail (graphMove_iff.mp step)

private theorem reachOfSource {strong : Bool} {G H : DeltaY.FiniteGraph.{u}}
    (history : DeltaY.SourceReach strong G H) :
    ZhouDeltaY.Reach strong (ofSource G) (ofSource H) := by
  induction history with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.tail (graphMove_iff.mpr step)

private theorem family_iff (strong : Bool) (G H : ZhouDeltaY.FiniteGraph.{u}) :
    ZhouDeltaY.Family strong G H ↔ DeltaY.SourceFamily strong (toSource G) (toSource H) := by
  constructor
  · rintro ⟨K, history, iso⟩
    exact ⟨toSource K, reachToSource history, iso⟩
  · rintro ⟨K, history, iso⟩
    exact ⟨ofSource K, reachOfSource history, iso⟩

private theorem threshold_iff (d : ℕ) : ZhouDeltaY.P.{u} d ↔ DeltaY.P.{u} d := by
  constructor
  · intro h G hd H
    simpa only [family_iff] using (h (ofSource G) hd (ofSource H))
  · intro h G hd H
    simpa only [family_iff] using (h (toSource G) hd (toSource H))

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨(threshold_iff 6).mpr DeltaY.zhou_sharp_threshold.1, ?_⟩
  intro d hd h
  exact DeltaY.zhou_sharp_threshold.2 d hd ((threshold_iff d).mp h)
