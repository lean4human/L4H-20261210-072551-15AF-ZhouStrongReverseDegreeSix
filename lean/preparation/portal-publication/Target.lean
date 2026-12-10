import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Equiv.Option

universe u

structure ZhouDeltaY.FiniteGraph where
  V : Type u
  graph : SimpleGraph V
  finiteV : Finite V

def ZhouDeltaY.FiniteGraph.MinDegree (G : ZhouDeltaY.FiniteGraph) (d : ℕ) : Prop :=
  ∀ x : G.V, d ≤ Nat.card ↥(G.graph.neighborSet x)

structure ZhouDeltaY.Site (V : Type*) where
  a : V
  b : V
  c : V
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

def ZhouDeltaY.Site.Has {V : Type*} (T : ZhouDeltaY.Site V) (x : V) : Prop :=
  x = T.a ∨ x = T.b ∨ x = T.c

/-- The equivalence places the new center at the image of `none`. -/
structure ZhouDeltaY.ForwardSpec {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) where
  T : ZhouDeltaY.Site A
  place : Option A ≃ B
  triangle : ∀ x y, T.Has x → T.Has y → x ≠ y → G.Adj x y
  old_old : ∀ x y, H.Adj (place (some x)) (place (some y)) ↔
    G.Adj x y ∧ ¬ (T.Has x ∧ T.Has y ∧ x ≠ y)
  center : ∀ x, H.Adj (place none) (place (some x)) ↔ T.Has x

/-- The equivalence identifies the deleted center and all surviving vertices. -/
structure ZhouDeltaY.ReverseSpec {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) where
  T : ZhouDeltaY.Site B
  place : Option B ≃ A
  center : ∀ x, G.Adj (place none) (place (some x)) ↔ T.Has x
  old_old : ∀ x y, H.Adj x y ↔
    G.Adj (place (some x)) (place (some y)) ∨ (T.Has x ∧ T.Has y ∧ x ≠ y)

def ZhouDeltaY.ReverseSpec.Independent {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B}
    (m : ZhouDeltaY.ReverseSpec G H) : Prop :=
  ∀ x y, m.T.Has x → m.T.Has y → x ≠ y → ¬ G.Adj (m.place (some x)) (m.place (some y))

def ZhouDeltaY.GraphMove {A B : Type*} (strong : Bool)
    (G : SimpleGraph A) (H : SimpleGraph B) : Prop :=
  Nonempty (ZhouDeltaY.ForwardSpec G H) ∨
    ∃ m : ZhouDeltaY.ReverseSpec G H, strong = true → m.Independent

abbrev ZhouDeltaY.Reach (strong : Bool) (G H : ZhouDeltaY.FiniteGraph.{u}) : Prop :=
  Relation.ReflTransGen (fun A B : ZhouDeltaY.FiniteGraph.{u} =>
    ZhouDeltaY.GraphMove strong A.graph B.graph) G H

def ZhouDeltaY.Family (strong : Bool) (G H : ZhouDeltaY.FiniteGraph.{u}) : Prop :=
  ∃ K : ZhouDeltaY.FiniteGraph.{u}, ZhouDeltaY.Reach strong G K ∧ Nonempty (K.graph ≃g H.graph)

/-- Every starting graph meeting the bound has the same two reachable families. -/
def ZhouDeltaY.P (d : ℕ) : Prop :=
  ∀ G : ZhouDeltaY.FiniteGraph.{u}, G.MinDegree d →
    ∀ H : ZhouDeltaY.FiniteGraph.{u}, ZhouDeltaY.Family false G H ↔ ZhouDeltaY.Family true G H

def wishpool_target_prop : Prop :=
  ZhouDeltaY.P.{u} 6 ∧ ∀ d : ℕ, d < 6 → ¬ ZhouDeltaY.P.{u} d
