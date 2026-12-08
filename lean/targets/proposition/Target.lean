import Mathlib

abbrev GridDDD.Vertex (m n : ℕ) := Fin m × Fin n

/-- The rectangular grid with m rows and n columns. -/
def GridDDD.graph (m n : ℕ) : SimpleGraph (GridDDD.Vertex m n) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph m) (SimpleGraph.pathGraph n)

/-- Possible edge lengths of simple paths between the specified vertices. -/
def GridDDD.pathLengths {m n : ℕ} (u v : GridDDD.Vertex m n) : Set ℕ :=
  {k | ∃ p : (GridDDD.graph m n).Walk u v, p.IsPath ∧ p.length = k}

/-- The length of a longest simple path. The only simple path from u to itself
has length zero. -/
noncomputable def GridDDD.detourDistance {m n : ℕ} (u v : GridDDD.Vertex m n) : ℕ :=
  sSup (GridDDD.pathLengths u v)

/-- Definition 1.1 of Alsinai and Ahmed. -/
def GridDDD.IsDDD {m n : ℕ} (S : Finset (GridDDD.Vertex m n)) : Prop :=
  S.Nonempty ∧ S ≠ Finset.univ ∧
    ∀ w ∉ S, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      GridDDD.detourDistance w u ≠ GridDDD.detourDistance w v

/-- Cardinalities of DDD sets maximal under inclusion. -/
def GridDDD.maximalOrders (m n : ℕ) : Set ℕ :=
  {k | ∃ S : Finset (GridDDD.Vertex m n), Maximal GridDDD.IsDDD S ∧ S.card = k}

/-- Both numbers equal two, with attainment and bounds against every maximal DDD set. -/
def wishpool_target_prop : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n →
    IsLeast (GridDDD.maximalOrders m n) 2 ∧
    IsGreatest (GridDDD.maximalOrders m n) 2
