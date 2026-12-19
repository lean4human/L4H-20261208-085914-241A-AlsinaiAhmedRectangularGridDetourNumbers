import Mathlib
import Target

private def vParity {m n : ℕ} (u : GridDDD.Vertex m n) : ℕ :=
  (u.1.val + u.2.val) % 2

private lemma pathGraph_adj_iff {k : ℕ} (a b : Fin k) :
    (SimpleGraph.pathGraph k).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  simp [SimpleGraph.pathGraph_adj]

private lemma grid_adj_iff {m n : ℕ} (u v : GridDDD.Vertex m n) :
    (GridDDD.graph m n).Adj u v ↔
      (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
      (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) := by
  simp [GridDDD.graph, SimpleGraph.boxProd_adj, pathGraph_adj_iff, and_comm, or_comm]

private lemma adj_parity {m n : ℕ} {u v : GridDDD.Vertex m n}
    (h : (GridDDD.graph m n).Adj u v) :
    (u.1.val + u.2.val + 1) % 2 = (v.1.val + v.2.val) % 2 := by
  rw [grid_adj_iff] at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
  · rw [h1]; omega
  · rw [h1]; omega
  · rw [h2]; omega
  · rw [h2]; omega

private lemma walk_parity {m n : ℕ} {u v : GridDDD.Vertex m n}
    (p : (GridDDD.graph m n).Walk u v) :
    (u.1.val + u.2.val + p.length) % 2 = (v.1.val + v.2.val) % 2 := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 := adj_parity hab
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma path_length_le {m n : ℕ} {u v : GridDDD.Vertex m n}
    (p : (GridDDD.graph m n).Walk u v) (hp : p.IsPath) :
    p.length + 1 ≤ m * n := by
  have hlen : p.support.length = p.length + 1 := p.length_support
  have hnodup : p.support.Nodup := hp.support_nodup
  have hcard : p.support.length ≤ Fintype.card (GridDDD.Vertex m n) :=
    hnodup.length_le_card
  have hmn : Fintype.card (GridDDD.Vertex m n) = m * n := by
    simp [GridDDD.Vertex]
  omega

private lemma pathLengths_bddAbove {m n : ℕ} (u v : GridDDD.Vertex m n) :
    BddAbove (GridDDD.pathLengths u v) := by
  refine ⟨m * n, ?_⟩
  rintro k ⟨p, hp, rfl⟩
  have := path_length_le p hp
  omega

private lemma row_reachable {m n : ℕ} (r : Fin m) (a b : Fin n) :
    (GridDDD.graph m n).Reachable (r, a) (r, b) := by
  suffices ∀ d : ℕ, ∀ x y : Fin n, x.val + d = y.val →
      (GridDDD.graph m n).Reachable (r, x) (r, y) by
    rcases le_total a.val b.val with h | h
    · exact this (b.val - a.val) a b (by omega)
    · exact (this (a.val - b.val) b a (by omega)).symm
  intro d
  induction d with
  | zero =>
    intro x y h
    have : x = y := Fin.ext (by omega)
    subst this
    exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro x y h
    have hx' : x.val + 1 < n := by omega
    let x' : Fin n := ⟨x.val + 1, hx'⟩
    have hadj : (GridDDD.graph m n).Adj (r, x) (r, x') := by
      rw [grid_adj_iff]
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    exact hadj.reachable.trans (ih x' y (by simp [x']; omega))

private lemma col_reachable {m n : ℕ} (c : Fin n) (a b : Fin m) :
    (GridDDD.graph m n).Reachable (a, c) (b, c) := by
  suffices ∀ d : ℕ, ∀ x y : Fin m, x.val + d = y.val →
      (GridDDD.graph m n).Reachable (x, c) (y, c) by
    rcases le_total a.val b.val with h | h
    · exact this (b.val - a.val) a b (by omega)
    · exact (this (a.val - b.val) b a (by omega)).symm
  intro d
  induction d with
  | zero =>
    intro x y h
    have : x = y := Fin.ext (by omega)
    subst this
    exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro x y h
    have hx' : x.val + 1 < m := by omega
    let x' : Fin m := ⟨x.val + 1, hx'⟩
    have hadj : (GridDDD.graph m n).Adj (x, c) (x', c) := by
      rw [grid_adj_iff]
      exact Or.inr ⟨rfl, Or.inl rfl⟩
    exact hadj.reachable.trans (ih x' y (by simp [x']; omega))

private lemma pathLengths_nonempty {m n : ℕ} (u v : GridDDD.Vertex m n) :
    (GridDDD.pathLengths u v).Nonempty := by
  have hreach : (GridDDD.graph m n).Reachable u v :=
    (row_reachable u.1 u.2 v.2).trans (col_reachable v.2 u.1 v.1)
  obtain ⟨w⟩ := hreach
  exact ⟨w.toPath.1.length, w.toPath.1, w.toPath.2, rfl⟩

private lemma detourDistance_mem {m n : ℕ} (u v : GridDDD.Vertex m n) :
    GridDDD.detourDistance u v ∈ GridDDD.pathLengths u v :=
  Nat.sSup_mem (pathLengths_nonempty u v) (pathLengths_bddAbove u v)

private lemma detourDistance_parity {m n : ℕ} (u v : GridDDD.Vertex m n) :
    GridDDD.detourDistance u v % 2 = (vParity u + vParity v) % 2 := by
  obtain ⟨p, _, hp⟩ := detourDistance_mem u v
  have h := walk_parity p
  rw [hp] at h
  simp only [vParity]
  omega

private lemma detourDistance_symm {m n : ℕ} (u v : GridDDD.Vertex m n) :
    GridDDD.detourDistance u v = GridDDD.detourDistance v u := by
  have hset : GridDDD.pathLengths u v = GridDDD.pathLengths v u := by
    ext k
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.reverse, hp.reverse, by simp⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.reverse, hp.reverse, by simp⟩
  simp [GridDDD.detourDistance, hset]

private lemma detourDistance_iso {m n m' n' : ℕ}
    (e : GridDDD.graph m n ≃g GridDDD.graph m' n') (u v : GridDDD.Vertex m n) :
    GridDDD.detourDistance (e u) (e v) = GridDDD.detourDistance u v := by
  have hset : GridDDD.pathLengths (e u) (e v) = GridDDD.pathLengths u v := by
    ext k
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(p.map e.symm.toHom).copy (by simp) (by simp), ?_, by simp⟩
      simpa using hp.map e.symm.injective
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.map e.toHom, hp.map e.injective, by simp⟩
  simp [GridDDD.detourDistance, hset]

private def gridTransposeIso (m n : ℕ) : GridDDD.graph m n ≃g GridDDD.graph n m where
  toFun := fun u => (u.2, u.1)
  invFun := fun u => (u.2, u.1)
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl
  map_rel_iff' := by
    intro u v
    simp [grid_adj_iff, or_comm]

private def gridHFlipIso (m n : ℕ) : GridDDD.graph m n ≃g GridDDD.graph m n where
  toFun := fun u => (u.1, u.2.rev)
  invFun := fun u => (u.1, u.2.rev)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, grid_adj_iff, Fin.val_rev, Fin.rev_inj]
    constructor <;> intro h <;> rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · exact Or.inl ⟨h1, Or.inr (by omega)⟩
    · exact Or.inl ⟨h1, Or.inl (by omega)⟩
    · exact Or.inr ⟨h2, Or.inl h1⟩
    · exact Or.inr ⟨h2, Or.inr h1⟩
    · exact Or.inl ⟨h1, Or.inr (by omega)⟩
    · exact Or.inl ⟨h1, Or.inl (by omega)⟩
    · exact Or.inr ⟨h2, Or.inl h1⟩
    · exact Or.inr ⟨h2, Or.inr h1⟩

private def gridVFlipIso (m n : ℕ) : GridDDD.graph m n ≃g GridDDD.graph m n where
  toFun := fun u => (u.1.rev, u.2)
  invFun := fun u => (u.1.rev, u.2)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, grid_adj_iff, Fin.val_rev, Fin.rev_inj]
    constructor <;> intro h <;> rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inl ⟨h1, Or.inr h2⟩
    · exact Or.inr ⟨h2, Or.inr (by omega)⟩
    · exact Or.inr ⟨h2, Or.inl (by omega)⟩
    · exact Or.inl ⟨h1, Or.inl h2⟩
    · exact Or.inl ⟨h1, Or.inr h2⟩
    · exact Or.inr ⟨h2, Or.inr (by omega)⟩
    · exact Or.inr ⟨h2, Or.inl (by omega)⟩

private lemma list_to_path {m n : ℕ} :
    ∀ (L : List (GridDDD.Vertex m n)) (u v : GridDDD.Vertex m n),
      L.head? = some u → L.getLast? = some v → L.Nodup →
      L.IsChain (GridDDD.graph m n).Adj →
      ∃ p : (GridDDD.graph m n).Walk u v, p.IsPath ∧ p.support = L := by
  intro L
  induction L with
  | nil =>
    intro u v h; simp at h
  | cons a rest ih =>
    intro u v hhead hlast hnodup hchain
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
    | cons b tail =>
      have hab : (GridDDD.graph m n).Adj a b := (List.isChain_cons_cons.mp hchain).1
      have hchain' : (b :: tail).IsChain (GridDDD.graph m n).Adj :=
        (List.isChain_cons_cons.mp hchain).2
      have hnodup' : (b :: tail).Nodup := (List.nodup_cons.mp hnodup).2
      have ha_not_mem : a ∉ b :: tail := (List.nodup_cons.mp hnodup).1
      have hlast' : (b :: tail).getLast? = some v := by
        simpa using hlast
      obtain ⟨p, hp, hsupp⟩ := ih b v rfl hlast' hnodup' hchain'
      refine ⟨SimpleGraph.Walk.cons hab p, ?_, by simp [hsupp]⟩
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨hp, by rwa [hsupp]⟩

private def cornerTargetVerts (m n : ℕ) (u : GridDDD.Vertex m n) : ℕ :=
  if (m * n) % 2 = 0 then
    if vParity u = 1 then m * n else m * n - 1
  else
    if vParity u = 0 then m * n else m * n - 1

private structure CornerPath (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (u : GridDDD.Vertex m n) where
  verts : List (GridDDD.Vertex m n)
  head_eq : verts.head? = some (⟨0, hm⟩, ⟨0, hn⟩)
  last_eq : verts.getLast? = some u
  nodup : verts.Nodup
  chain : verts.IsChain (GridDDD.graph m n).Adj
  len_eq : verts.length = cornerTargetVerts m n u
  hasBottomEdge : 3 ≤ n → ∃ p₁ p₂ a b,
    verts = p₁ ++ a :: b :: p₂ ∧
    a.1.val = m - 1 ∧ b.1.val = m - 1 ∧
    (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)

private lemma detourDistance_eq_of_cornerPath {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (u : GridDDD.Vertex m n) (cp : CornerPath m n (by omega) (by omega) u) :
    GridDDD.detourDistance (⟨0, by omega⟩, ⟨0, by omega⟩) u =
      cornerTargetVerts m n u - 1 := by
  have hle : GridDDD.detourDistance (⟨0, by omega⟩, ⟨0, by omega⟩) u ≤
      cornerTargetVerts m n u - 1 := by
    obtain ⟨p, hp, hlen⟩ := detourDistance_mem (⟨0, by omega⟩, ⟨0, by omega⟩) u
    have h1 := path_length_le p hp
    have h2 := walk_parity p
    rw [hlen] at h1 h2
    simp only [zero_add] at h2
    have hmn : 4 ≤ m * n := Nat.mul_le_mul hm hn
    simp only [cornerTargetVerts, vParity]
    by_cases he : (m * n) % 2 = 0 <;> by_cases hu : (u.1.val + u.2.val) % 2 = 1 <;>
      by_cases hu0 : (u.1.val + u.2.val) % 2 = 0 <;> simp [he, hu, hu0] <;> omega
  have hge : cornerTargetVerts m n u - 1 ≤
      GridDDD.detourDistance (⟨0, by omega⟩, ⟨0, by omega⟩) u := by
    obtain ⟨p, hp, hsupp⟩ := list_to_path cp.verts _ _ cp.head_eq cp.last_eq cp.nodup cp.chain
    have hplen : p.length = cornerTargetVerts m n u - 1 := by
      have hs := p.length_support
      rw [hsupp, cp.len_eq] at hs
      omega
    exact le_csSup (pathLengths_bddAbove _ _) ⟨p, hp, hplen⟩
  omega


/-!  List chain and consecutive-edge helpers -/

private lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hlink : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons y ys =>
        simp only [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hlink x y rfl rfl, h₂⟩
    | cons x' xs' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h₁ ⊢
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      intro a b ha hb
      exact hlink a b (by simpa using ha) hb

private lemma isChain_reverse_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {l : List α} (h : l.IsChain R) :
    l.reverse.IsChain R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.isChain_cons_cons] at h
      rw [List.reverse_cons]
      refine isChain_append_of_adj (ih h.2) (by simp) ?_
      intro a b ha hb
      simp only [List.head?_singleton, Option.some.injEq] at hb
      subst hb
      have ha' : (y :: ys).head? = some a := by
        simpa [List.getLast?_reverse] using ha
      simp only [List.head?_cons, Option.some.injEq] at ha'
      subst ha'
      exact hsym x y h.1

private lemma isChain_map_of_adj {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (f : α → β) (hf : ∀ a b, R a b → S (f a) (f b)) {l : List α} (h : l.IsChain R) :
    (l.map f).IsChain S := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.isChain_cons_cons, List.map_cons] at h ⊢
      exact ⟨hf x y h.1, ih h.2⟩

private lemma split_append_left {α : Type*} {l₁ l₂ p₁ p₂ : List α} {a b : α}
    (h : l₁ = p₁ ++ a :: b :: p₂) :
    l₁ ++ l₂ = p₁ ++ a :: b :: (p₂ ++ l₂) := by
  rw [h]; simp [List.append_assoc]

private lemma split_append_right {α : Type*} {l₁ l₂ p₁ p₂ : List α} {a b : α}
    (h : l₂ = p₁ ++ a :: b :: p₂) :
    l₁ ++ l₂ = (l₁ ++ p₁) ++ a :: b :: p₂ := by
  rw [h]; simp [List.append_assoc]

private lemma split_reverse {α : Type*} {l p₁ p₂ : List α} {a b : α}
    (h : l = p₁ ++ a :: b :: p₂) :
    l.reverse = p₂.reverse ++ b :: a :: p₁.reverse := by
  rw [h]; simp [List.append_assoc]

/-!  Row segments via List.ofFn -/

private def rowAsc (m n : ℕ) (r : Fin m) (a b : ℕ) (hb : b < n) : List (GridDDD.Vertex m n) :=
  List.ofFn fun k : Fin (b + 1 - a) => (r, ⟨a + k.val, by omega⟩)

private lemma rowAsc_length (m n : ℕ) (r : Fin m) (a b : ℕ) (hb : b < n) :
    (rowAsc m n r a b hb).length = b + 1 - a := by
  simp [rowAsc]

private lemma rowAsc_mem (m n : ℕ) (r : Fin m) (a b : ℕ) (hb : b < n) (hab : a ≤ b)
    (u : GridDDD.Vertex m n) :
    u ∈ rowAsc m n r a b hb ↔ u.1 = r ∧ a ≤ u.2.val ∧ u.2.val ≤ b := by
  simp only [rowAsc, List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨rfl, by simp, by simp; omega⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨u.2.val - a, by omega⟩, ?_⟩
    refine Prod.ext h1.symm (Fin.ext (by simp; omega))

private lemma rowAsc_nodup (m n : ℕ) (r : Fin m) (a b : ℕ) (hb : b < n) :
    (rowAsc m n r a b hb).Nodup := by
  unfold rowAsc
  rw [List.nodup_ofFn]
  intro k₁ k₂ h
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  ext; omega

private lemma rowAsc_head? (m n : ℕ) (r : Fin m) (a b : ℕ) (hb : b < n) (hab : a ≤ b) :
    (rowAsc m n r a b hb).head? = some (r, ⟨a, by omega⟩) := by
  have hlen : 0 < (rowAsc m n r a b hb).length := by rw [rowAsc_length]; omega
  cases h : rowAsc m n r a b hb with
  | nil => rw [h] at hlen; simp at hlen
  | cons x xs =>
    have h0 : (rowAsc m n r a b hb)[0]'hlen = x := by simp [h]
    simp only [rowAsc, List.getElem_ofFn, Nat.add_zero] at h0
    simp [h0]

private lemma rowAsc_getLast? (m n : ℕ) (r : Fin m) (a b : ℕ) (hb : b < n) (hab : a ≤ b) :
    (rowAsc m n r a b hb).getLast? = some (r, ⟨b, hb⟩) := by
  have hlen : 0 < (rowAsc m n r a b hb).length := by rw [rowAsc_length]; omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp only [rowAsc, List.length_ofFn, List.getElem_ofFn]
  congr 1; refine Prod.ext rfl (Fin.ext (by simp; omega))

private lemma rowAsc_isChain (m n : ℕ) (r : Fin m) (a b : ℕ) (hb : b < n) :
    (rowAsc m n r a b hb).IsChain (GridDDD.graph m n).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [rowAsc, List.length_ofFn] at hi
  simp only [rowAsc, List.getElem_ofFn, grid_adj_iff]
  left; exact ⟨trivial, Or.inl (by omega)⟩

private lemma rowAsc_split_first (m n : ℕ) (r : Fin m) (a b : ℕ) (hb : b < n) (hlt : a < b) :
    ∃ tail, rowAsc m n r a b hb = (r, ⟨a, by omega⟩) :: (r, ⟨a + 1, by omega⟩) :: tail := by
  have hlen : 2 ≤ (rowAsc m n r a b hb).length := by rw [rowAsc_length]; omega
  cases h : rowAsc m n r a b hb with
  | nil => rw [h] at hlen; simp at hlen
  | cons x xs =>
    cases xs with
    | nil => rw [h] at hlen; simp at hlen
    | cons y tail =>
      have h0 : (rowAsc m n r a b hb)[0]'(by omega) = x := by simp [h]
      have h1 : (rowAsc m n r a b hb)[1]'(by omega) = y := by simp [h]
      simp only [rowAsc, List.getElem_ofFn, Nat.add_zero] at h0 h1
      exact ⟨tail, by rw [← h0, ← h1]⟩

private def rowDesc (m n : ℕ) (r : Fin m) (b a : ℕ) (hb : b < n) : List (GridDDD.Vertex m n) :=
  (rowAsc m n r a b hb).reverse

private lemma rowDesc_length (m n : ℕ) (r : Fin m) (b a : ℕ) (hb : b < n) :
    (rowDesc m n r b a hb).length = b + 1 - a := by
  simp [rowDesc, rowAsc_length]

private lemma rowDesc_mem (m n : ℕ) (r : Fin m) (b a : ℕ) (hb : b < n) (hab : a ≤ b)
    (u : GridDDD.Vertex m n) :
    u ∈ rowDesc m n r b a hb ↔ u.1 = r ∧ a ≤ u.2.val ∧ u.2.val ≤ b := by
  simp [rowDesc, rowAsc_mem m n r a b hb hab]

private lemma rowDesc_nodup (m n : ℕ) (r : Fin m) (b a : ℕ) (hb : b < n) :
    (rowDesc m n r b a hb).Nodup :=
  List.nodup_reverse.mpr (rowAsc_nodup m n r a b hb)

private lemma rowDesc_head? (m n : ℕ) (r : Fin m) (b a : ℕ) (hb : b < n) (hab : a ≤ b) :
    (rowDesc m n r b a hb).head? = some (r, ⟨b, hb⟩) := by
  simp [rowDesc, List.head?_reverse, rowAsc_getLast? m n r a b hb hab]

private lemma rowDesc_getLast? (m n : ℕ) (r : Fin m) (b a : ℕ) (hb : b < n) (hab : a ≤ b) :
    (rowDesc m n r b a hb).getLast? = some (r, ⟨a, by omega⟩) := by
  simp [rowDesc, List.getLast?_reverse, rowAsc_head? m n r a b hb hab]

private lemma rowDesc_isChain (m n : ℕ) (r : Fin m) (b a : ℕ) (hb : b < n) :
    (rowDesc m n r b a hb).IsChain (GridDDD.graph m n).Adj :=
  isChain_reverse_symm (fun _ _ h => h.symm) (rowAsc_isChain m n r a b hb)

private lemma rowDesc_split_edge (m n : ℕ) (r : Fin m) (b a : ℕ) (hb : b < n) (hlt : a < b) :
    ∃ p₁, rowDesc m n r b a hb =
      p₁ ++ (r, ⟨a + 1, by omega⟩) :: (r, ⟨a, by omega⟩) :: [] := by
  obtain ⟨tail, htail⟩ := rowAsc_split_first m n r a b hb hlt
  refine ⟨tail.reverse, ?_⟩
  unfold rowDesc
  rw [htail]; simp [List.append_assoc]

/-!  Base case m = 2: vertical zigzag + tail -/

private def zigzag2 (n : ℕ) : ∀ c : ℕ, c ≤ n → List (GridDDD.Vertex 2 n)
  | 0, _ => []
  | c + 1, hc =>
    zigzag2 n c (by omega) ++
      if c % 2 = 0 then
        [(⟨0, by omega⟩, ⟨c, by omega⟩), (⟨1, by omega⟩, ⟨c, by omega⟩)]
      else
        [(⟨1, by omega⟩, ⟨c, by omega⟩), (⟨0, by omega⟩, ⟨c, by omega⟩)]

private lemma zigzag2_length (n c : ℕ) (hc : c ≤ n) :
    (zigzag2 n c hc).length = 2 * c := by
  induction c with
  | zero => simp [zigzag2]
  | succ c ih =>
    simp only [zigzag2, List.length_append]
    split_ifs <;> simp [ih (by omega)] <;> omega

private lemma zigzag2_mem (n c : ℕ) (hc : c ≤ n) (u : GridDDD.Vertex 2 n) :
    u ∈ zigzag2 n c hc ↔ u.2.val < c := by
  induction c with
  | zero => simp [zigzag2]
  | succ c ih =>
    simp only [zigzag2, List.mem_append]
    rw [ih (by omega)]
    split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false]
    · constructor
      · rintro (h | rfl | rfl) <;> simp <;> omega
      · intro h
        by_cases hlt : u.2.val < c
        · exact Or.inl hlt
        · have heq : u.2.val = c := by omega
          rcases u with ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
          simp only at heq
          have : r = 0 ∨ r = 1 := by omega
          rcases this with rfl | rfl
          · exact Or.inr (Or.inl (by ext <;> simp [heq]))
          · exact Or.inr (Or.inr (by ext <;> simp [heq]))
    · constructor
      · rintro (h | rfl | rfl) <;> simp <;> omega
      · intro h
        by_cases hlt : u.2.val < c
        · exact Or.inl hlt
        · have heq : u.2.val = c := by omega
          rcases u with ⟨⟨r, hr⟩, ⟨j, hj⟩⟩
          simp only at heq
          have : r = 0 ∨ r = 1 := by omega
          rcases this with rfl | rfl
          · exact Or.inr (Or.inr (by ext <;> simp [heq]))
          · exact Or.inr (Or.inl (by ext <;> simp [heq]))

private lemma zigzag2_nodup (n c : ℕ) (hc : c ≤ n) :
    (zigzag2 n c hc).Nodup := by
  induction c with
  | zero => simp [zigzag2]
  | succ c ih =>
    simp only [zigzag2]
    rw [List.nodup_append]
    refine ⟨ih (by omega), ?_, ?_⟩
    · split_ifs <;> simp
    · intro x hx y hy hxy
      subst hxy
      rw [zigzag2_mem] at hx
      split_ifs at hy <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
        rcases hy with rfl | rfl <;> simp at hx

private lemma zigzag2_head? (n c : ℕ) (hc : c ≤ n) (hc0 : 0 < c) :
    (zigzag2 n c hc).head? = some (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  induction c with
  | zero => omega
  | succ c ih =>
    cases c with
    | zero => simp [zigzag2]
    | succ c' =>
      simp only [zigzag2]
      rw [List.head?_append_of_ne_nil]
      · exact ih (by omega) (by omega)
      · intro hnil
        have hlen := zigzag2_length n (c' + 1) (by omega)
        rw [show zigzag2 n (c' + 1) (by omega) = [] from hnil] at hlen; simp at hlen

private lemma zigzag2_getLast? (n c : ℕ) (hc : c ≤ n) (hc0 : 0 < c) :
    (zigzag2 n c hc).getLast? =
      some (if c % 2 = 1 then (⟨1, by omega⟩, ⟨c - 1, by omega⟩)
            else (⟨0, by omega⟩, ⟨c - 1, by omega⟩)) := by
  cases c with
  | zero => omega
  | succ c =>
    simp only [zigzag2, Nat.add_sub_cancel]
    by_cases hp : c % 2 = 0
    · have hp1 : (c + 1) % 2 = 1 := by omega
      simp [hp, hp1]
    · have hp1 : (c + 1) % 2 ≠ 1 := by omega
      simp [hp, hp1]

private lemma zigzag2_isChain (n c : ℕ) (hc : c ≤ n) :
    (zigzag2 n c hc).IsChain (GridDDD.graph 2 n).Adj := by
  induction c with
  | zero => simp [zigzag2]
  | succ c ih =>
    simp only [zigzag2]
    refine isChain_append_of_adj (ih (by omega)) ?_ ?_
    · split_ifs <;> simp [grid_adj_iff]
    · intro a b ha hb
      cases c with
      | zero => simp [zigzag2] at ha
      | succ c' =>
        rw [zigzag2_getLast? n (c' + 1) (by omega) (by omega)] at ha
        simp only [Option.some.injEq] at ha
        subst ha
        by_cases hp : (c' + 1) % 2 = 0
        · simp only [hp, ↓reduceIte, List.head?_cons, Option.some.injEq] at hb
          subst hb
          have h1 : (c' + 1) % 2 ≠ 1 := by omega
          simp [h1, grid_adj_iff]
        · simp only [hp, ↓reduceIte, List.head?_cons, Option.some.injEq] at hb
          subst hb
          have h1 : (c' + 1) % 2 = 1 := by omega
          simp [h1, grid_adj_iff]

private lemma zigzag2_split_bottom (n c : ℕ) (hc : c ≤ n) (hc2 : 2 ≤ c) :
    ∃ p₂, zigzag2 n c hc =
      [(⟨0, by omega⟩, ⟨0, by omega⟩)] ++
      (⟨1, by omega⟩, ⟨0, by omega⟩) :: (⟨1, by omega⟩, ⟨1, by omega⟩) :: p₂ := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases hc1 : c = 1
    · subst hc1
      exact ⟨[(⟨0, by omega⟩, ⟨1, by omega⟩)], by simp [zigzag2]⟩
    · obtain ⟨p₂, hp₂⟩ := ih (by omega) (by omega)
      refine ⟨p₂ ++ (if c % 2 = 0 then [(⟨0, by omega⟩, ⟨c, by omega⟩), (⟨1, by omega⟩, ⟨c, by omega⟩)] else [(⟨1, by omega⟩, ⟨c, by omega⟩), (⟨0, by omega⟩, ⟨c, by omega⟩)]), ?_⟩
      simp only [zigzag2, hp₂, List.append_assoc, List.cons_append]

private def path2xN_odd (n : ℕ) (hn : 2 ≤ n) (u : GridDDD.Vertex 2 n)
    (hodd : vParity u = 1) :
    CornerPath 2 n (by omega) (by omega) u := by
  by_cases hc0 : u.2.val = 0
  · have hr1 : u.1 = ⟨1, by omega⟩ := by
      have := u.1.isLt; simp only [vParity] at hodd; exact Fin.ext (by dsimp; omega)
    let L := rowAsc 2 n ⟨0, by omega⟩ 0 (n - 1) (by omega) ++
             rowDesc 2 n ⟨1, by omega⟩ (n - 1) 0 (by omega)
    refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil]
      · exact rowAsc_head? 2 n ⟨0, by omega⟩ 0 (n - 1) (by omega) (by omega)
      · intro h; have := rowAsc_length 2 n ⟨0, by omega⟩ 0 (n - 1) (by omega); rw [h] at this; simp at this
    · rw [List.getLast?_append_of_ne_nil]
      · rw [rowDesc_getLast? 2 n ⟨1, by omega⟩ (n - 1) 0 (by omega) (by omega)]
        congr 1; exact Prod.ext hr1.symm (Fin.ext (by simp [hc0]))
      · intro h; have := rowDesc_length 2 n ⟨1, by omega⟩ (n - 1) 0 (by omega); rw [h] at this; simp at this
    · rw [List.nodup_append]
      refine ⟨rowAsc_nodup _ _ _ _ _ _, rowDesc_nodup _ _ _ _ _ _, ?_⟩
      intro x hx y hy hxy; subst hxy
      rw [rowAsc_mem _ _ _ _ _ _ (by omega)] at hx
      rw [rowDesc_mem _ _ _ _ _ _ (by omega)] at hy
      have := hx.1.symm.trans hy.1; simp at this
    · refine isChain_append_of_adj (rowAsc_isChain _ _ _ _ _ _) (rowDesc_isChain _ _ _ _ _ _) ?_
      intro a b ha hb
      rw [rowAsc_getLast? _ _ _ _ _ _ (by omega)] at ha
      rw [rowDesc_head? _ _ _ _ _ _ (by omega)] at hb
      simp only [Option.some.injEq] at ha hb; subst ha; subst hb
      simp [grid_adj_iff]
    · simp only [L, List.length_append, rowAsc_length, rowDesc_length, cornerTargetVerts, hodd]
      have : (2 * n) % 2 = 0 := by omega
      simp [this]; omega
    · intro hn3
      obtain ⟨p₁, hp₁⟩ := rowDesc_split_edge 2 n ⟨1, by omega⟩ (n - 1) 0 (by omega) (by omega)
      exact ⟨_, [], _, _, split_append_right hp₁, rfl, rfl, Or.inr rfl⟩
  · have hc_pos : 0 < u.2.val := by omega
    by_cases hcp : u.2.val % 2 = 1
    · have hr0 : u.1 = ⟨0, by omega⟩ := by have := u.1.isLt; simp only [vParity] at hodd; exact Fin.ext (by dsimp; omega)
      let L := zigzag2 n u.2.val (by omega) ++
               rowAsc 2 n ⟨1, by omega⟩ u.2.val (n - 1) (by omega) ++
               rowDesc 2 n ⟨0, by omega⟩ (n - 1) u.2.val (by omega)
      refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [L]; rw [List.append_assoc, List.head?_append_of_ne_nil]
        · exact zigzag2_head? n u.2.val (by omega) hc_pos
        · intro h; have := zigzag2_length n u.2.val (by omega); rw [h] at this; simp at this; omega
      · rw [List.getLast?_append_of_ne_nil]
        · rw [rowDesc_getLast? 2 n ⟨0, by omega⟩ (n - 1) u.2.val (by omega) (by omega)]
          congr 1; exact Prod.ext hr0.symm (Fin.ext rfl)
        · intro h; have := rowDesc_length 2 n ⟨0, by omega⟩ (n - 1) u.2.val (by omega); rw [h] at this; simp at this; omega
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨zigzag2_nodup _ _ _, rowAsc_nodup _ _ _ _ _ _, ?_⟩, rowDesc_nodup _ _ _ _ _ _, ?_⟩
        · intro x hx y hy hxy; subst hxy
          rw [zigzag2_mem] at hx; rw [rowAsc_mem _ _ _ _ _ _ (by omega)] at hy; omega
        · intro x hx y hy hxy; subst hxy
          rw [rowDesc_mem _ _ _ _ _ _ (by omega)] at hy
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [zigzag2_mem] at hx; omega
          · rw [rowAsc_mem _ _ _ _ _ _ (by omega)] at hx
            have := hx.1.symm.trans hy.1; simp at this
      · refine isChain_append_of_adj
          (isChain_append_of_adj (zigzag2_isChain _ _ _) (rowAsc_isChain _ _ _ _ _ _) ?_)
          (rowDesc_isChain _ _ _ _ _ _) ?_
        · intro a b ha hb
          rw [zigzag2_getLast? n u.2.val (by omega) hc_pos] at ha
          rw [rowAsc_head? 2 n ⟨1, by omega⟩ u.2.val (n - 1) (by omega) (by omega)] at hb
          simp only [hcp, ↓reduceIte, Option.some.injEq] at ha hb; subst ha; subst hb
          simp [grid_adj_iff]; omega
        · intro a b ha hb
          rw [List.getLast?_append_of_ne_nil] at ha
          · rw [rowAsc_getLast? _ _ _ _ _ _ (by omega)] at ha
            rw [rowDesc_head? _ _ _ _ _ _ (by omega)] at hb
            simp only [Option.some.injEq] at ha hb; subst ha; subst hb
            simp [grid_adj_iff]
          · intro h; have := rowAsc_length 2 n ⟨1, by omega⟩ u.2.val (n - 1) (by omega); rw [h] at this; simp at this; omega
      · simp only [L, List.length_append, zigzag2_length, rowAsc_length, rowDesc_length,
          cornerTargetVerts, hodd]
        have : (2 * n) % 2 = 0 := by omega
        simp [this]; omega
      · intro hn3
        by_cases hlt : u.2.val < n - 1
        · obtain ⟨tail, htail⟩ := rowAsc_split_first 2 n ⟨1, by omega⟩ u.2.val (n - 1) (by omega) hlt
          have h1 : zigzag2 n u.2.val (by omega) ++ rowAsc 2 n ⟨1, by omega⟩ u.2.val (n - 1) (by omega) =
              (zigzag2 n u.2.val (by omega) ++ []) ++ _ :: _ :: tail :=
            split_append_right (p₁ := []) htail
          exact ⟨_, _, _, _, split_append_left h1, rfl, rfl, Or.inl rfl⟩
        · obtain ⟨p₂, hp₂⟩ := zigzag2_split_bottom n u.2.val (by omega) (by omega)
          exact ⟨_, _, _, _, split_append_left (split_append_left hp₂), rfl, rfl, Or.inl rfl⟩
    · have hc2 : 2 ≤ u.2.val := by omega
      have hr1 : u.1 = ⟨1, by omega⟩ := by have := u.1.isLt; simp only [vParity] at hodd; exact Fin.ext (by dsimp; omega)
      let L := zigzag2 n u.2.val (by omega) ++
               rowAsc 2 n ⟨0, by omega⟩ u.2.val (n - 1) (by omega) ++
               rowDesc 2 n ⟨1, by omega⟩ (n - 1) u.2.val (by omega)
      refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [L]; rw [List.append_assoc, List.head?_append_of_ne_nil]
        · exact zigzag2_head? n u.2.val (by omega) hc_pos
        · intro h; have := zigzag2_length n u.2.val (by omega); rw [h] at this; simp at this; omega
      · rw [List.getLast?_append_of_ne_nil]
        · rw [rowDesc_getLast? 2 n ⟨1, by omega⟩ (n - 1) u.2.val (by omega) (by omega)]
          congr 1; exact Prod.ext hr1.symm (Fin.ext rfl)
        · intro h; have := rowDesc_length 2 n ⟨1, by omega⟩ (n - 1) u.2.val (by omega); rw [h] at this; simp at this; omega
      · rw [List.nodup_append, List.nodup_append]
        refine ⟨⟨zigzag2_nodup _ _ _, rowAsc_nodup _ _ _ _ _ _, ?_⟩, rowDesc_nodup _ _ _ _ _ _, ?_⟩
        · intro x hx y hy hxy; subst hxy
          rw [zigzag2_mem] at hx; rw [rowAsc_mem _ _ _ _ _ _ (by omega)] at hy; omega
        · intro x hx y hy hxy; subst hxy
          rw [rowDesc_mem _ _ _ _ _ _ (by omega)] at hy
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · rw [zigzag2_mem] at hx; omega
          · rw [rowAsc_mem _ _ _ _ _ _ (by omega)] at hx
            have := hx.1.symm.trans hy.1; simp at this
      · refine isChain_append_of_adj
          (isChain_append_of_adj (zigzag2_isChain _ _ _) (rowAsc_isChain _ _ _ _ _ _) ?_)
          (rowDesc_isChain _ _ _ _ _ _) ?_
        · intro a b ha hb
          rw [zigzag2_getLast? n u.2.val (by omega) hc_pos] at ha
          rw [rowAsc_head? 2 n ⟨0, by omega⟩ u.2.val (n - 1) (by omega) (by omega)] at hb
          simp only [hcp, ↓reduceIte, Option.some.injEq] at ha hb; subst ha; subst hb
          simp [grid_adj_iff]; omega
        · intro a b ha hb
          rw [List.getLast?_append_of_ne_nil] at ha
          · rw [rowAsc_getLast? _ _ _ _ _ _ (by omega)] at ha
            rw [rowDesc_head? _ _ _ _ _ _ (by omega)] at hb
            simp only [Option.some.injEq] at ha hb; subst ha; subst hb
            simp [grid_adj_iff]
          · intro h; have := rowAsc_length 2 n ⟨0, by omega⟩ u.2.val (n - 1) (by omega); rw [h] at this; simp at this; omega
      · simp only [L, List.length_append, zigzag2_length, rowAsc_length, rowDesc_length,
          cornerTargetVerts, hodd]
        have : (2 * n) % 2 = 0 := by omega
        simp [this]; omega
      · intro _
        obtain ⟨p₂, hp₂⟩ := zigzag2_split_bottom n u.2.val (by omega) hc2
        exact ⟨_, _, _, _, split_append_left (split_append_left hp₂), rfl, rfl, Or.inl rfl⟩

private def path2xN (n : ℕ) (hn : 2 ≤ n) (u : GridDDD.Vertex 2 n)
    (hu : u ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)) :
    CornerPath 2 n (by omega) (by omega) u := by
  by_cases hodd : vParity u = 1
  · exact path2xN_odd n hn u hodd
  · have hc_pos : 0 < u.2.val := by
      by_contra h0
      have hc0 : u.2.val = 0 := by omega
      have hr0 : u.1.val = 0 := by simp only [vParity] at hodd; omega
      exact hu (by ext <;> simp [hr0, hc0])
    by_cases hn2 : n = 2
    · subst hn2
      have hu11 : u = (⟨1, by omega⟩, ⟨1, by omega⟩) := by
        have h1 := u.1.isLt; have h2 := u.2.isLt
        simp only [vParity] at hodd
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      refine ⟨[(0, 0), (1, 0), (1, 1)],
        rfl, by simp [hu11], by decide, by simp [grid_adj_iff],
        by simp [hu11, cornerTargetVerts, vParity], fun h => by omega⟩
    · by_cases hn3 : n = 3
      · subst hn3
        -- Only 2 even-parity vertices u != (0,0) in 2x3: (1,1) and (0,2)!
        rcases u with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
        interval_cases r <;> interval_cases c <;> try (simp [vParity] at hodd) <;> try (exfalso; exact hu rfl)
        · -- (0, 2)
          refine ⟨[(0,0),(0,1),(1,1),(1,2),(0,2)], rfl, rfl, by decide,
            by simp [grid_adj_iff], by simp [cornerTargetVerts, vParity],
            fun _ => ⟨[(0,0),(0,1)], [(0,2)], (1,1), (1,2), rfl, rfl, rfl, Or.inl rfl⟩⟩
        · -- (1, 1)
          refine ⟨[(0,0),(0,1),(0,2),(1,2),(1,1)], rfl, rfl, by decide,
            by simp [grid_adj_iff], by simp [cornerTargetVerts, vParity],
            fun _ => ⟨[(0,0),(0,1),(0,2)], [], (1,2), (1,1), rfl, rfl, rfl, Or.inr rfl⟩⟩
      · -- n >= 4: prepend (0,0) to shifted path2xN_odd (n - 1)
        let u' : GridDDD.Vertex 2 (n - 1) := (u.1, ⟨u.2.val - 1, by omega⟩)
        have hu'_odd : vParity u' = 1 := by
          simp only [vParity, u'] at hodd ⊢; omega
        let sub := path2xN_odd (n - 1) (by omega) u' hu'_odd
        let shift : GridDDD.Vertex 2 (n - 1) → GridDDD.Vertex 2 n :=
          fun p => (p.1, ⟨p.2.val + 1, by omega⟩)
        have hshift_inj : Function.Injective shift := by
          intro a b hab; simp only [shift, Prod.mk.injEq, Fin.mk.injEq] at hab
          exact Prod.ext hab.1 (Fin.ext (by omega))
        have hshift_adj : ∀ a b, (GridDDD.graph 2 (n - 1)).Adj a b →
            (GridDDD.graph 2 n).Adj (shift a) (shift b) := by
          intro a b hab; rw [grid_adj_iff] at hab ⊢
          rcases hab with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
          · exact Or.inl ⟨h1, Or.inl (by simp [shift]; omega)⟩
          · exact Or.inl ⟨h1, Or.inr (by simp [shift]; omega)⟩
          · exact Or.inr ⟨by simp [shift, h2], Or.inl h1⟩
          · exact Or.inr ⟨by simp [shift, h2], Or.inr h1⟩
        let L := (⟨0, by omega⟩, ⟨0, by omega⟩) :: sub.verts.map shift
        refine ⟨L, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · have hne : sub.verts.map shift ≠ [] := by
            intro h; have hlen := sub.len_eq
            have hnil : sub.verts = [] := List.map_eq_nil_iff.mp h
            rw [hnil] at hlen; simp only [cornerTargetVerts] at hlen; split_ifs at hlen <;> simp at hlen <;> omega
          rw [List.getLast?_cons_of_ne_nil hne, List.getLast?_map, sub.last_eq]
          simp only [Option.map_some, Option.some.injEq, shift, u']
          exact Prod.ext rfl (Fin.ext (by simp; omega))
        · rw [List.nodup_cons]
          refine ⟨?_, sub.nodup.map hshift_inj⟩
          simp only [List.mem_map, not_exists, not_and]
          intro x _ hx
          have := congrArg (fun p => p.2.val) hx; simp [shift] at this
        · refine isChain_append_of_adj (l₁ := [(⟨0, by omega⟩, ⟨0, by omega⟩)])
            (l₂ := sub.verts.map shift) (by simp) (isChain_map_of_adj shift hshift_adj sub.chain) ?_
          intro a b ha hb
          simp only [List.getLast?_singleton, Option.some.injEq] at ha; subst ha
          rw [List.head?_map, sub.head_eq] at hb
          simp only [Option.map_some, Option.some.injEq] at hb; subst hb
          simp [shift, grid_adj_iff]
        · have h2n : (2 * n) % 2 = 0 := by omega
          have h2n1 : (2 * (n - 1)) % 2 = 0 := by omega
          have hsub : sub.verts.length = 2 * (n - 1) := by
            rw [sub.len_eq]; simp [cornerTargetVerts, hu'_odd, h2n1]
          have htarg : cornerTargetVerts 2 n u = 2 * n - 1 := by
            simp [cornerTargetVerts, h2n, hodd]
          simp only [L, List.length_cons, List.length_map, hsub, htarg]; omega
        · intro _
          obtain ⟨p₁, p₂, a, b, hsp, ha, hb, hab⟩ := sub.hasBottomEdge (by omega)
          refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩) :: p₁.map shift, p₂.map shift, shift a, shift b, ?_, ha, hb, ?_⟩
          · simp [L, hsp]
          · simp only [shift]; omega

/-!  Base case 3 x 3 -/

private def base3x3List (u : GridDDD.Vertex 3 3) : List (GridDDD.Vertex 3 3) :=
  match u.1.val, u.2.val with
  | 0, 1 => [(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(0,2),(0,1)]
  | 0, 2 => [(0,0),(1,0),(2,0),(2,1),(2,2),(1,2),(1,1),(0,1),(0,2)]
  | 1, 0 => [(0,0),(0,1),(0,2),(1,2),(2,2),(2,1),(2,0),(1,0)]
  | 1, 1 => [(0,0),(0,1),(0,2),(1,2),(2,2),(2,1),(2,0),(1,0),(1,1)]
  | 1, 2 => [(0,0),(1,0),(2,0),(2,1),(1,1),(0,1),(0,2),(1,2)]
  | 2, 0 => [(0,0),(0,1),(0,2),(1,2),(2,2),(2,1),(1,1),(1,0),(2,0)]
  | 2, 1 => [(0,0),(1,0),(1,1),(0,1),(0,2),(1,2),(2,2),(2,1)]
  | _, _ => [(0,0),(0,1),(0,2),(1,2),(1,1),(1,0),(2,0),(2,1),(2,2)]

private def path3x3 (u : GridDDD.Vertex 3 3) (hu : u ≠ (0, 0)) :
    CornerPath 3 3 (by omega) (by omega) u := by
  refine ⟨base3x3List u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · revert u hu; decide
  · revert u hu; decide
  · revert u hu; decide
  · have hadj_eq : (GridDDD.graph 3 3).Adj =
        fun u v => (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) ∨
                   (u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)) :=
      funext fun a => funext fun b => propext (grid_adj_iff a b)
    rw [hadj_eq]; revert u hu; decide
  · revert u hu; decide
  · intro _
    revert u hu
    intro ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ hu
    interval_cases r <;> interval_cases c <;> try (exfalso; exact hu rfl)
    · exact ⟨[(0,0),(1,0)], [(2,2),(1,2),(0,2),(0,1)], (2,0), (2,1), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨[(0,0),(1,0)], [(2,2),(1,2),(1,1),(0,1),(0,2)], (2,0), (2,1), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨[(0,0),(0,1),(0,2),(1,2)], [(2,0),(1,0)], (2,2), (2,1), rfl, rfl, rfl, Or.inr rfl⟩
    · exact ⟨[(0,0),(0,1),(0,2),(1,2)], [(2,0),(1,0),(1,1)], (2,2), (2,1), rfl, rfl, rfl, Or.inr rfl⟩
    · exact ⟨[(0,0),(1,0)], [(1,1),(0,1),(0,2),(1,2)], (2,0), (2,1), rfl, rfl, rfl, Or.inl rfl⟩
    · exact ⟨[(0,0),(0,1),(0,2),(1,2)], [(1,1),(1,0),(2,0)], (2,2), (2,1), rfl, rfl, rfl, Or.inr rfl⟩
    · exact ⟨[(0,0),(1,0),(1,1),(0,1),(0,2),(1,2)], [], (2,2), (2,1), rfl, rfl, rfl, Or.inr rfl⟩
    · exact ⟨[(0,0),(0,1),(0,2),(1,2),(1,1),(1,0)], [(2,2)], (2,0), (2,1), rfl, rfl, rfl, Or.inl rfl⟩


/-!  Inductive combinators: spliceBottom2, topPeel, topPeel3, transpose -/

private def bottomPatch (m n j : ℕ) (hm : 4 ≤ m) (hj : j + 1 < n) :
    List (GridDDD.Vertex m n) :=
  rowDesc m n ⟨m - 2, by omega⟩ j 0 (by omega) ++
  rowAsc m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega) ++
  rowDesc m n ⟨m - 2, by omega⟩ (n - 1) (j + 1) (by omega)

private lemma bottomPatch_length (m n j : ℕ) (hm : 4 ≤ m) (hj : j + 1 < n) :
    (bottomPatch m n j hm hj).length = 2 * n := by
  simp only [bottomPatch, List.length_append, rowDesc_length, rowAsc_length]
  omega

private lemma bottomPatch_mem (m n j : ℕ) (hm : 4 ≤ m) (hj : j + 1 < n)
    (u : GridDDD.Vertex m n) :
    u ∈ bottomPatch m n j hm hj ↔ m - 2 ≤ u.1.val := by
  simp only [bottomPatch, List.mem_append,
    rowDesc_mem m n ⟨m - 2, by omega⟩ j 0 (by omega) (by omega),
    rowAsc_mem m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega) (by omega),
    rowDesc_mem m n ⟨m - 2, by omega⟩ (n - 1) (j + 1) (by omega) (by omega)]
  constructor
  · rintro ((⟨h1, _, _⟩ | ⟨h1, _, _⟩) | ⟨h1, _, _⟩) <;> rw [h1] <;> simp <;> omega
  · intro h
    have hu1 := u.1.isLt; have hu2 := u.2.isLt
    have hr : u.1.val = m - 2 ∨ u.1.val = m - 1 := by omega
    rcases hr with hr | hr
    · by_cases hc : u.2.val ≤ j
      · exact Or.inl (Or.inl ⟨Fin.ext hr, by omega, hc⟩)
      · exact Or.inr ⟨Fin.ext hr, by omega, by omega⟩
    · exact Or.inl (Or.inr ⟨Fin.ext hr, by omega, by omega⟩)

private lemma bottomPatch_nodup (m n j : ℕ) (hm : 4 ≤ m) (hj : j + 1 < n) :
    (bottomPatch m n j hm hj).Nodup := by
  unfold bottomPatch
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨rowDesc_nodup _ _ _ _ _ _, rowAsc_nodup _ _ _ _ _ _, ?_⟩, rowDesc_nodup _ _ _ _ _ _, ?_⟩
  · intro x hx y hy hxy; subst hxy
    rw [rowDesc_mem _ _ _ _ _ _ (by omega)] at hx
    rw [rowAsc_mem _ _ _ _ _ _ (by omega)] at hy
    have := congrArg Fin.val (hx.1.symm.trans hy.1); simp at this; omega
  · intro x hx y hy hxy; subst hxy
    rw [rowDesc_mem _ _ _ _ _ _ (by omega)] at hy
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [rowDesc_mem _ _ _ _ _ _ (by omega)] at hx; omega
    · rw [rowAsc_mem _ _ _ _ _ _ (by omega)] at hx
      have := congrArg Fin.val (hx.1.symm.trans hy.1); simp at this; omega

private lemma bottomPatch_head? (m n j : ℕ) (hm : 4 ≤ m) (hj : j + 1 < n) :
    (bottomPatch m n j hm hj).head? = some (⟨m - 2, by omega⟩, ⟨j, by omega⟩) := by
  unfold bottomPatch
  rw [List.append_assoc, List.head?_append_of_ne_nil]
  · exact rowDesc_head? m n ⟨m - 2, by omega⟩ j 0 (by omega) (by omega)
  · intro h; have := rowDesc_length m n ⟨m - 2, by omega⟩ j 0 (by omega); rw [h] at this; simp at this

private lemma bottomPatch_getLast? (m n j : ℕ) (hm : 4 ≤ m) (hj : j + 1 < n) :
    (bottomPatch m n j hm hj).getLast? = some (⟨m - 2, by omega⟩, ⟨j + 1, hj⟩) := by
  unfold bottomPatch
  rw [List.getLast?_append_of_ne_nil]
  · exact rowDesc_getLast? m n ⟨m - 2, by omega⟩ (n - 1) (j + 1) (by omega) (by omega)
  · intro h; have := rowDesc_length m n ⟨m - 2, by omega⟩ (n - 1) (j + 1) (by omega); rw [h] at this; simp at this; omega

private lemma bottomPatch_isChain (m n j : ℕ) (hm : 4 ≤ m) (hj : j + 1 < n) :
    (bottomPatch m n j hm hj).IsChain (GridDDD.graph m n).Adj := by
  unfold bottomPatch
  refine isChain_append_of_adj
    (isChain_append_of_adj (rowDesc_isChain _ _ _ _ _ _) (rowAsc_isChain _ _ _ _ _ _) ?_)
    (rowDesc_isChain _ _ _ _ _ _) ?_
  · intro a b ha hb
    rw [rowDesc_getLast? _ _ _ _ _ _ (by omega)] at ha
    rw [rowAsc_head? _ _ _ _ _ _ (by omega)] at hb
    simp only [Option.some.injEq] at ha hb; subst ha; subst hb
    rw [grid_adj_iff]; right; exact ⟨rfl, Or.inl (by simp; omega)⟩
  · intro a b ha hb
    rw [List.getLast?_append_of_ne_nil] at ha
    · rw [rowAsc_getLast? _ _ _ _ _ _ (by omega)] at ha
      rw [rowDesc_head? _ _ _ _ _ _ (by omega)] at hb
      simp only [Option.some.injEq] at ha hb; subst ha; subst hb
      rw [grid_adj_iff]; right; exact ⟨rfl, Or.inr (by simp; omega)⟩
    · intro h; have := rowAsc_length m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega); rw [h] at this; simp at this

private lemma bottomPatch_split_bottom (m n j : ℕ) (hm : 4 ≤ m) (hj : j + 1 < n) :
    ∃ p₁ p₂, bottomPatch m n j hm hj =
      p₁ ++ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) :: (⟨m - 1, by omega⟩, ⟨1, by omega⟩) :: p₂ := by
  obtain ⟨tail, htail⟩ := rowAsc_split_first m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega) (by omega)
  unfold bottomPatch
  have h1 : rowDesc m n ⟨m - 2, by omega⟩ j 0 (by omega) ++ rowAsc m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega) =
      (rowDesc m n ⟨m - 2, by omega⟩ j 0 (by omega) ++ []) ++
      (⟨m - 1, by omega⟩, ⟨0, by omega⟩) :: (⟨m - 1, by omega⟩, ⟨1, by omega⟩) :: tail :=
    split_append_right (p₁ := []) htail
  exact ⟨_, _, split_append_left h1⟩

private lemma bottomPatch_split_rightEdge (m n j : ℕ) (hm : 4 ≤ m) (hj : j + 1 < n) :
    ∃ p₁ p₂, bottomPatch m n j hm hj =
      p₁ ++ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) :: (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩) :: p₂ := by
  have hlen1 : 0 < (rowAsc m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega)).length := by
    rw [rowAsc_length]; omega
  have hlen2 : 0 < (rowDesc m n ⟨m - 2, by omega⟩ (n - 1) (j + 1) (by omega)).length := by
    rw [rowDesc_length]; omega
  have hlast := rowAsc_getLast? m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega) (by omega)
  have hne1 : rowAsc m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega) ≠ [] := by
    intro h; rw [h] at hlen1; simp at hlen1
  have hgl : (rowAsc m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega)).getLast hne1 =
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) :=
    Option.some.inj (by rw [← List.getLast?_eq_some_getLast hne1, hlast])
  let init1 := (rowAsc m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega)).dropLast
  have hinit1 : rowAsc m n ⟨m - 1, by omega⟩ 0 (n - 1) (by omega) =
      init1 ++ [(⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)] := by
    have hdp := List.dropLast_append_getLast hne1
    rw [hgl] at hdp
    exact hdp.symm
  obtain ⟨tail2, htail2⟩ : ∃ l, rowDesc m n ⟨m - 2, by omega⟩ (n - 1) (j + 1) (by omega) =
      (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩) :: l := by
    have hhead := rowDesc_head? m n ⟨m - 2, by omega⟩ (n - 1) (j + 1) (by omega) (by omega)
    cases h : rowDesc m n ⟨m - 2, by omega⟩ (n - 1) (j + 1) (by omega) with
    | nil => rw [h] at hhead; simp at hhead
    | cons x xs =>
      rw [h] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      exact ⟨xs, rfl⟩
  refine ⟨rowDesc m n ⟨m - 2, by omega⟩ j 0 (by omega) ++ init1, tail2, ?_⟩
  unfold bottomPatch
  rw [hinit1, htail2]; simp [List.append_assoc]

private lemma exists_spliceBottom2 {m n : ℕ} (hm : 4 ≤ m) (hn : 3 ≤ n)
    (u : GridDDD.Vertex m n) (hr : u.1.val < m - 2)
    (sub : CornerPath (m - 2) n (by omega) (by omega) (⟨u.1.val, hr⟩, u.2)) :
    ∃ cp : CornerPath m n (by omega) (by omega) u,
      ∃ p₁ p₂ a b, cp.verts = p₁ ++ a :: b :: p₂ ∧
        a.2.val = n - 1 ∧ b.2.val = n - 1 ∧
        (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) := by
  let emb : GridDDD.Vertex (m - 2) n → GridDDD.Vertex m n :=
    fun p => (⟨p.1.val, by omega⟩, p.2)
  have hemb_inj : Function.Injective emb := by
    intro a b h; simp only [emb, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) h.2
  have hemb_adj : ∀ a b, (GridDDD.graph (m - 2) n).Adj a b →
      (GridDDD.graph m n).Adj (emb a) (emb b) := by
    intro a b h; rw [grid_adj_iff] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨by simp [emb, h1], h2⟩
    · exact Or.inr ⟨h2, h1⟩
  obtain ⟨p₁, p₂, a, b, hsp, ha, hb, hab⟩ := sub.hasBottomEdge hn
  let j := min a.2.val b.2.val
  have hj : j + 1 < n := by omega
  let patch := if a.2.val + 1 = b.2.val then bottomPatch m n j hm hj
               else (bottomPatch m n j hm hj).reverse
  have hpatch_len : patch.length = 2 * n := by
    simp only [patch]; split_ifs <;> simp [bottomPatch_length]
  have hpatch_mem : ∀ x, x ∈ patch ↔ m - 2 ≤ x.1.val := by
    intro x; simp only [patch]; split_ifs <;> simp [bottomPatch_mem]
  have hpatch_nodup : patch.Nodup := by
    simp only [patch]; split_ifs
    · exact bottomPatch_nodup m n j hm hj
    · exact List.nodup_reverse.mpr (bottomPatch_nodup m n j hm hj)
  have hpatch_chain : patch.IsChain (GridDDD.graph m n).Adj := by
    simp only [patch]; split_ifs
    · exact bottomPatch_isChain m n j hm hj
    · exact isChain_reverse_symm (fun _ _ h => h.symm) (bottomPatch_isChain m n j hm hj)
  have hpatch_head : patch.head? = some (⟨m - 2, by omega⟩, a.2) := by
    simp only [patch]; split_ifs with hlt
    · rw [bottomPatch_head?]; congr 1; exact Prod.ext rfl (Fin.ext (by simp [j]; omega))
    · rw [List.head?_reverse, bottomPatch_getLast?]
      congr 1; exact Prod.ext rfl (Fin.ext (by simp [j]; omega))
  have hpatch_last : patch.getLast? = some (⟨m - 2, by omega⟩, b.2) := by
    simp only [patch]; split_ifs with hlt
    · rw [bottomPatch_getLast?]; congr 1; exact Prod.ext rfl (Fin.ext (by simp [j]; omega))
    · rw [List.getLast?_reverse, bottomPatch_head?]
      congr 1; exact Prod.ext rfl (Fin.ext (by simp [j]; omega))
  let pre := (p₁ ++ [a]).map emb
  let suf := (b :: p₂).map emb
  let L := pre ++ patch ++ suf
  have hsub_eq : sub.verts = (p₁ ++ [a]) ++ (b :: p₂) := by rw [hsp]; simp [List.append_assoc]
  let hcp : CornerPath m n (by omega) (by omega) u := by
    refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hpa : (p₁ ++ [a]).head? = some (⟨0, by omega⟩, ⟨0, by omega⟩) := by
        have hhead_sub := sub.head_eq
        rw [hsub_eq, List.head?_append] at hhead_sub
        cases h : (p₁ ++ [a]).head? with
        | none => simp at h
        | some x => rw [h] at hhead_sub; simpa using hhead_sub
      rw [show L = pre ++ (patch ++ suf) by simp [L, List.append_assoc], List.head?_append]
      simp only [pre, List.head?_map, hpa, Option.map_some, Option.some_or, emb]
    · have hbp : (b :: p₂).getLast? = some (⟨u.1.val, hr⟩, u.2) := by
        have hlast_sub := sub.last_eq
        rw [hsub_eq, List.getLast?_append] at hlast_sub
        cases h : (b :: p₂).getLast? with
        | none => simp at h
        | some x => rw [h] at hlast_sub; simpa using hlast_sub
      simp only [L, List.getLast?_append, suf, List.getLast?_map, hbp, Option.map_some, Option.some_or,
        Option.some.injEq, emb]
    · have hnd_sub : ((p₁ ++ [a]) ++ (b :: p₂)).Nodup := by rw [← hsub_eq]; exact sub.nodup
      have hnd_map : (pre ++ suf).Nodup := by
        rw [← List.map_append]; exact hnd_sub.map hemb_inj
      rw [List.nodup_append] at hnd_map
      simp only [L]
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨hnd_map.1, hpatch_nodup, ?_⟩, hnd_map.2.1, ?_⟩
      · intro x hx y hy hxy; subst hxy
        rw [hpatch_mem] at hy
        simp only [pre, List.mem_map] at hx
        rcases hx with ⟨z, _, rfl⟩; simp [emb] at hy; omega
      · intro x hx y hy hxy; subst hxy
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hnd_map.2.2 x hx x hy rfl
        · rw [hpatch_mem] at hx
          simp only [suf, List.mem_map] at hy
          rcases hy with ⟨z, _, rfl⟩; simp [emb] at hx; omega
    · have hch_sub : ((p₁ ++ [a]) ++ (b :: p₂)).IsChain (GridDDD.graph (m - 2) n).Adj := by
        rw [← hsub_eq]; exact sub.chain
      have hch_pre : pre.IsChain (GridDDD.graph m n).Adj :=
        isChain_map_of_adj emb hemb_adj (List.IsChain.left_of_append hch_sub)
      have hch_suf : suf.IsChain (GridDDD.graph m n).Adj :=
        isChain_map_of_adj emb hemb_adj (List.IsChain.right_of_append hch_sub)
      refine isChain_append_of_adj (isChain_append_of_adj hch_pre hpatch_chain ?_) hch_suf ?_
      · intro x y hx hy
        have hx' : x = emb a := by
          rw [show pre = p₁.map emb ++ [emb a] by simp [pre]] at hx
          simp [List.getLast?_append_of_ne_nil] at hx; exact hx.symm
        subst hx'
        rw [hpatch_head] at hy; simp only [Option.some.injEq] at hy; subst hy
        rw [grid_adj_iff]; right; exact ⟨rfl, Or.inl (by simp [emb]; omega)⟩
      · intro x y hx hy
        have hp_ne : patch ≠ [] := by intro h; rw [h] at hpatch_len; simp at hpatch_len; omega
        rw [List.getLast?_append_of_ne_nil (l₁ := pre) hp_ne, hpatch_last] at hx
        simp only [Option.some.injEq] at hx; subst hx
        simp only [suf, List.map_cons, List.head?_cons, Option.some.injEq] at hy; subst hy
        rw [grid_adj_iff]; right; refine ⟨rfl, Or.inr ?_⟩; dsimp [emb]; have := hb; omega
    · have hlen_sub : sub.verts.length = (p₁ ++ [a]).length + (b :: p₂).length := by
        rw [hsub_eq, List.length_append]
      have hLlen : L.length = sub.verts.length + 2 * n := by
        simp only [L, List.length_append, hpatch_len, pre, suf, List.length_map, hlen_sub]
        omega
      rw [hLlen, sub.len_eq]
      simp only [cornerTargetVerts, vParity]
      have hmn : (m - 2) * n + 2 * n = m * n := by
        have := Nat.sub_add_cancel (show 2 ≤ m by omega)
        calc (m - 2) * n + 2 * n = (m - 2 + 2) * n := by rw [Nat.add_mul]
          _ = m * n := by rw [this]
      have hpar : (m - 2) * n % 2 = m * n % 2 := by omega
      have hge2 : 2 ≤ (m - 2) * n := by
        calc 2 ≤ 2 * 3 := by omega
          _ ≤ (m - 2) * n := Nat.mul_le_mul (by omega) (by omega)
      rw [hpar]
      by_cases he : m * n % 2 = 0 <;> by_cases hp1 : (u.1.val + u.2.val) % 2 = 1 <;>
        by_cases hp0 : (u.1.val + u.2.val) % 2 = 0 <;> simp [he, hp1, hp0] <;> omega
    · intro _
      obtain ⟨q₁, q₂, hq⟩ := bottomPatch_split_bottom m n j hm hj
      by_cases hlt : a.2.val + 1 = b.2.val
      · have hp_eq : patch = q₁ ++ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ::
            (⟨m - 1, by omega⟩, ⟨1, by omega⟩) :: q₂ := by simp [patch, hlt, hq]
        exact ⟨_, _, _, _, split_append_left (split_append_right hp_eq), rfl, rfl, Or.inl rfl⟩
      · have hp_eq : patch = q₂.reverse ++ (⟨m - 1, by omega⟩, ⟨1, by omega⟩) ::
            (⟨m - 1, by omega⟩, ⟨0, by omega⟩) :: q₁.reverse := by
          simp only [patch, hlt, ↓reduceIte]; exact split_reverse hq
        exact ⟨_, _, _, _, split_append_left (split_append_right hp_eq), rfl, rfl, Or.inr rfl⟩
  refine ⟨hcp, ?_⟩
  obtain ⟨r₁, r₂, hr_eq⟩ := bottomPatch_split_rightEdge m n j hm hj
  change ∃ p₁ p₂ a b, L = p₁ ++ a :: b :: p₂ ∧ _
  by_cases hlt : a.2.val + 1 = b.2.val
  · have hp_eq : patch = r₁ ++ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) ::
        (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩) :: r₂ := by simp [patch, hlt, hr_eq]
    exact ⟨_, _, _, _, split_append_left (split_append_right hp_eq), rfl, rfl, Or.inr (by dsimp; omega)⟩
  · have hp_eq : patch = r₂.reverse ++ (⟨m - 2, by omega⟩, ⟨n - 1, by omega⟩) ::
        (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) :: r₁.reverse := by
      simp only [patch, hlt, ↓reduceIte]; exact split_reverse hr_eq
    exact ⟨_, _, _, _, split_append_left (split_append_right hp_eq), rfl, rfl, Or.inl (by dsimp; omega)⟩

private def topPeel {m n : ℕ} (hm : 4 ≤ m) (hn : 2 ≤ n)
    (u : GridDDD.Vertex m n) (hr : 2 ≤ u.1.val)
    (sub : CornerPath (m - 2) n (by omega) (by omega) (⟨u.1.val - 2, by omega⟩, u.2)) :
    CornerPath m n (by omega) (by omega) u := by
  let top := rowAsc m n ⟨0, by omega⟩ 0 (n - 1) (by omega) ++
             rowDesc m n ⟨1, by omega⟩ (n - 1) 0 (by omega)
  let shift : GridDDD.Vertex (m - 2) n → GridDDD.Vertex m n :=
    fun p => (⟨p.1.val + 2, by omega⟩, p.2)
  have hshift_inj : Function.Injective shift := by
    intro a b h; simp only [shift, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Prod.ext (Fin.ext (by omega)) h.2
  have hshift_adj : ∀ a b, (GridDDD.graph (m - 2) n).Adj a b →
      (GridDDD.graph m n).Adj (shift a) (shift b) := by
    intro a b h; rw [grid_adj_iff] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · exact Or.inl ⟨by simp [shift, h1], h2⟩
    · exact Or.inr ⟨h2, by simp [shift]; omega⟩
  let L := top ++ sub.verts.map shift
  refine ⟨L, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [L, top, List.append_assoc]
    rw [List.head?_append_of_ne_nil]
    · exact rowAsc_head? m n ⟨0, by omega⟩ 0 (n - 1) (by omega) (by omega)
    · intro h; have := rowAsc_length m n ⟨0, by omega⟩ 0 (n - 1) (by omega); rw [h] at this; simp at this
  · have hne : sub.verts.map shift ≠ [] := by
      intro h; have hnil := List.map_eq_nil_iff.mp h
      have hlen := sub.len_eq; rw [hnil] at hlen
      simp only [cornerTargetVerts] at hlen
      have hge : 4 ≤ (m - 2) * n := Nat.mul_le_mul (show 2 ≤ m - 2 by omega) hn
      split_ifs at hlen <;> simp at hlen <;> omega
    simp only [L]; rw [List.getLast?_append_of_ne_nil (l₁ := top) hne, List.getLast?_map, sub.last_eq]
    simp only [Option.map_some, Option.some.injEq, shift]
    exact Prod.ext (Fin.ext (by simp; omega)) rfl
  · simp only [L, top]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨rowAsc_nodup _ _ _ _ _ _, rowDesc_nodup _ _ _ _ _ _, ?_⟩, sub.nodup.map hshift_inj, ?_⟩
    · intro x hx y hy hxy; subst hxy
      rw [rowAsc_mem _ _ _ _ _ _ (by omega)] at hx
      rw [rowDesc_mem _ _ _ _ _ _ (by omega)] at hy
      have := congrArg Fin.val (hx.1.symm.trans hy.1); simp at this
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_map] at hy
      rcases hy with ⟨z, _, rfl⟩
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [rowAsc_mem _ _ _ _ _ _ (by omega)] at hx
        have := congrArg Fin.val hx.1; simp [shift] at this
      · rw [rowDesc_mem _ _ _ _ _ _ (by omega)] at hx
        have := congrArg Fin.val hx.1; simp [shift] at this
  · have htop_ch : top.IsChain (GridDDD.graph m n).Adj := by
      refine isChain_append_of_adj (rowAsc_isChain _ _ _ _ _ _) (rowDesc_isChain _ _ _ _ _ _) ?_
      intro a b ha hb
      rw [rowAsc_getLast? _ _ _ _ _ _ (by omega)] at ha
      rw [rowDesc_head? _ _ _ _ _ _ (by omega)] at hb
      simp only [Option.some.injEq] at ha hb; subst ha; subst hb
      simp [grid_adj_iff]
    refine isChain_append_of_adj htop_ch (isChain_map_of_adj shift hshift_adj sub.chain) ?_
    intro a b ha hb
    have hrd_ne : rowDesc m n ⟨1, by omega⟩ (n - 1) 0 (by omega) ≠ [] := by
      intro h; have := rowDesc_length m n ⟨1, by omega⟩ (n - 1) 0 (by omega); rw [h] at this; simp at this
    simp only [top] at ha
    rw [List.getLast?_append_of_ne_nil (l₁ := rowAsc m n ⟨0, by omega⟩ 0 (n - 1) (by omega)) hrd_ne,
      rowDesc_getLast? _ _ _ _ _ _ (by omega)] at ha
    rw [List.head?_map, sub.head_eq] at hb
    simp only [Option.some.injEq, Option.map_some] at ha hb; subst ha; subst hb
    rw [grid_adj_iff]; right; exact ⟨rfl, Or.inl (by simp [shift])⟩
  · simp only [L, top, List.length_append, List.length_map, rowAsc_length, rowDesc_length, sub.len_eq]
    simp only [cornerTargetVerts, vParity]
    have hmn : (m - 2) * n + 2 * n = m * n := by
      calc (m - 2) * n + 2 * n = (m - 2 + 2) * n := by rw [Nat.add_mul]
        _ = m * n := by rw [Nat.sub_add_cancel (by omega)]
    have hpar : (m - 2) * n % 2 = m * n % 2 := by omega
    have hup : (u.1.val - 2 + u.2.val) % 2 = (u.1.val + u.2.val) % 2 := by omega
    have hge4 : 4 ≤ (m - 2) * n := Nat.mul_le_mul (show 2 ≤ m - 2 by omega) hn
    simp only [hpar, hup]
    by_cases he : m * n % 2 = 0 <;> by_cases hp1 : (u.1.val + u.2.val) % 2 = 1 <;>
      by_cases hp0 : (u.1.val + u.2.val) % 2 = 0 <;> simp [he, hp1, hp0] <;> omega
  · intro hn3
    obtain ⟨p₁, p₂, a, b, hsp, ha, hb, hab⟩ := sub.hasBottomEdge hn3
    refine ⟨top ++ p₁.map shift, p₂.map shift, shift a, shift b, ?_, ?_, ?_, hab⟩
    · simp [L, hsp, List.append_assoc]
    · simp only [shift]; omega
    · simp only [shift]; omega

private def topPeel3_20 {m : ℕ} (hm : 4 ≤ m)
    (sub : CornerPath (m - 2) 3 (by omega) (by omega) (⟨0, by omega⟩, ⟨2, by omega⟩)) :
    CornerPath m 3 (by omega) (by omega) (⟨2, by omega⟩, ⟨0, by omega⟩) := by
  let top : List (GridDDD.Vertex m 3) :=
    [(⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0), (⟨1, by omega⟩, 1),
     (⟨0, by omega⟩, 1), (⟨0, by omega⟩, 2), (⟨1, by omega⟩, 2)]
  let shiftFlip : GridDDD.Vertex (m - 2) 3 → GridDDD.Vertex m 3 :=
    fun p => (⟨p.1.val + 2, by omega⟩, p.2.rev)
  have hsf_inj : Function.Injective shiftFlip := by
    intro a b h; simp only [shiftFlip, Prod.mk.injEq, Fin.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext (Fin.ext (by omega)) h.2
  have hsf_adj : ∀ a b, (GridDDD.graph (m - 2) 3).Adj a b →
      (GridDDD.graph m 3).Adj (shiftFlip a) (shiftFlip b) := by
    intro a b h; rw [grid_adj_iff] at h ⊢
    rcases h with ⟨h1, h2 | h2⟩ | ⟨h2, h1 | h1⟩
    · exact Or.inl ⟨by simp [shiftFlip, h1], Or.inr (by simp [shiftFlip, Fin.val_rev]; omega)⟩
    · exact Or.inl ⟨by simp [shiftFlip, h1], Or.inl (by simp [shiftFlip, Fin.val_rev]; omega)⟩
    · exact Or.inr ⟨by simp [shiftFlip, h2], Or.inl (by simp [shiftFlip]; omega)⟩
    · exact Or.inr ⟨by simp [shiftFlip, h2], Or.inr (by simp [shiftFlip]; omega)⟩
  let L := top ++ sub.verts.map shiftFlip
  refine ⟨L, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : sub.verts.map shiftFlip ≠ [] := by
      intro h; have hnil := List.map_eq_nil_iff.mp h
      have hlen := sub.len_eq; rw [hnil] at hlen
      simp only [cornerTargetVerts] at hlen
      have hge : 6 ≤ (m - 2) * 3 := by omega
      split_ifs at hlen <;> simp at hlen <;> omega
    simp only [L]; rw [List.getLast?_append_of_ne_nil (l₁ := top) hne, List.getLast?_map, sub.last_eq]
    simp only [Option.map_some, Option.some.injEq, shiftFlip]
    exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp [Fin.val_rev]))
  · rw [List.nodup_append]
    refine ⟨?_, sub.nodup.map hsf_inj, ?_⟩
    · simp only [top, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, Fin.mk.injEq, not_or, not_and]
      simp only [top, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq, Fin.mk.injEq, not_or, not_and, List.nodup_nil, and_true]
      repeat' constructor
      all_goals (intro h; try omega; try (simp at h))
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_map] at hy
      rcases hy with ⟨z, _, rfl⟩
      simp only [top, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h | h <;>
        (have := congrArg (fun p : GridDDD.Vertex m 3 => p.1.val) h; simp [shiftFlip] at this)
  · have htop_ch : top.IsChain (GridDDD.graph m 3).Adj := by
      simp only [top, List.isChain_cons_cons, List.isChain_singleton, grid_adj_iff]
      refine ⟨Or.inr ⟨trivial, Or.inl (by simp)⟩, Or.inl ⟨trivial, Or.inl (by simp)⟩,
        Or.inr ⟨trivial, Or.inr (by simp)⟩, Or.inl ⟨trivial, Or.inl (by simp)⟩,
        Or.inr ⟨trivial, Or.inl (by simp)⟩, trivial⟩
    refine isChain_append_of_adj htop_ch (isChain_map_of_adj shiftFlip hsf_adj sub.chain) ?_
    intro a b ha hb
    simp only [top, List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at ha; subst ha
    rw [List.head?_map, sub.head_eq] at hb
    simp only [Option.map_some, Option.some.injEq] at hb; subst hb
    rw [grid_adj_iff]; right
    exact ⟨Fin.ext (by simp [shiftFlip, Fin.val_rev]), Or.inl (by simp [shiftFlip])⟩
  · simp only [L, top, List.length_append, List.length_cons, List.length_nil, List.length_map,
      sub.len_eq, cornerTargetVerts, vParity]
    have hmn : (m - 2) * 3 + 6 = m * 3 := by omega
    have hpar : (m - 2) * 3 % 2 = m * 3 % 2 := by omega
    have hge6 : 6 ≤ (m - 2) * 3 := by omega
    rw [hpar]
    by_cases he : m * 3 % 2 = 0 <;> simp [he] <;> omega
  · intro _
    obtain ⟨p₁, p₂, a, b, hsp, ha, hb, hab⟩ := sub.hasBottomEdge (by omega)
    refine ⟨top ++ p₁.map shiftFlip, p₂.map shiftFlip, shiftFlip a, shiftFlip b, ?_, ?_, ?_, ?_⟩
    · simp [L, hsp, List.append_assoc]
    · simp only [shiftFlip]; omega
    · simp only [shiftFlip]; omega
    · have ha2 := a.2.isLt; have hb2 := b.2.isLt; simp only [shiftFlip, Fin.val_rev]; omega

private def transposeCornerPath {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : GridDDD.Vertex m n) (cp : CornerPath n m hn hm (u.2, u.1))
    (hbot : 3 ≤ n → ∃ p₁ p₂ a b, cp.verts = p₁ ++ a :: b :: p₂ ∧
      a.2.val = m - 1 ∧ b.2.val = m - 1 ∧
      (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val)) :
    CornerPath m n hm hn u := by
  let tr : GridDDD.Vertex n m → GridDDD.Vertex m n := fun p => (p.2, p.1)
  have htr_inj : Function.Injective tr := fun a b h => by
    simp only [tr, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  have htr_adj : ∀ a b, (GridDDD.graph n m).Adj a b → (GridDDD.graph m n).Adj (tr a) (tr b) := by
    intro a b h; rw [grid_adj_iff] at h ⊢; exact h.symm
  refine ⟨cp.verts.map tr, ?_, ?_, cp.nodup.map htr_inj,
    isChain_map_of_adj tr htr_adj cp.chain, ?_, ?_⟩
  · rw [List.head?_map, cp.head_eq]; rfl
  · rw [List.getLast?_map, cp.last_eq]; rfl
  · rw [List.length_map, cp.len_eq]
    have h1 : n * m = m * n := Nat.mul_comm n m
    have h2 : u.2.val + u.1.val = u.1.val + u.2.val := Nat.add_comm _ _
    simp only [cornerTargetVerts, vParity]
    by_cases he1 : n * m % 2 = 0 <;> by_cases he2 : m * n % 2 = 0 <;>
      by_cases p1 : (u.2.val + u.1.val) % 2 = 1 <;> by_cases p2 : (u.1.val + u.2.val) % 2 = 1 <;>
      by_cases q1 : (u.2.val + u.1.val) % 2 = 0 <;> by_cases q2 : (u.1.val + u.2.val) % 2 = 0 <;>
      simp [he1, he2, p1, p2, q1, q2] <;> omega
  · intro hn3
    obtain ⟨p₁, p₂, a, b, hsp, ha, hb, hab⟩ := hbot hn3
    exact ⟨p₁.map tr, p₂.map tr, tr a, tr b, by simp [hsp], ha, hb, hab⟩

private lemma topPeel_hasRightEdge3 {m : ℕ} (hm : 4 ≤ m)
    (u : GridDDD.Vertex m 3) (hr : 2 ≤ u.1.val)
    (sub : CornerPath (m - 2) 3 (by omega) (by omega) (⟨u.1.val - 2, by omega⟩, u.2)) :
    ∃ p₁ p₂ a b, (topPeel hm (by omega) u hr sub).verts = p₁ ++ a :: b :: p₂ ∧
      a.2.val = 2 ∧ b.2.val = 2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) := by
  -- In topPeel, top = [(0,0),(0,1),(0,2),(1,2),(1,1),(1,0)] which has (0,2) -- (1,2)!
  dsimp only [topPeel]
  have h1 : rowAsc m 3 ⟨0, by omega⟩ 0 2 (by omega) =
      [(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), (⟨0, by omega⟩, 2)] := by
    simp [rowAsc, List.ofFn_succ]
  have h2 : rowDesc m 3 ⟨1, by omega⟩ 2 0 (by omega) =
      [(⟨1, by omega⟩, 2), (⟨1, by omega⟩, 1), (⟨1, by omega⟩, 0)] := by
    simp [rowDesc, rowAsc, List.ofFn_succ]
  refine ⟨[(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1)],
    [(⟨1, by omega⟩, 1), (⟨1, by omega⟩, 0)] ++ sub.verts.map (fun p => (⟨p.1.val + 2, by omega⟩, p.2)),
    (⟨0, by omega⟩, 2), (⟨1, by omega⟩, 2), ?_, rfl, rfl, Or.inl rfl⟩
  rw [h1, h2]; simp [List.append_assoc]

private lemma topPeel3_20_hasRightEdge3 {m : ℕ} (hm : 4 ≤ m)
    (sub : CornerPath (m - 2) 3 (by omega) (by omega) (⟨0, by omega⟩, ⟨2, by omega⟩)) :
    ∃ p₁ p₂ a b, (topPeel3_20 hm sub).verts = p₁ ++ a :: b :: p₂ ∧
      a.2.val = 2 ∧ b.2.val = 2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val) := by
  dsimp only [topPeel3_20]
  refine ⟨[(⟨0, by omega⟩, 0), (⟨1, by omega⟩, 0), (⟨1, by omega⟩, 1), (⟨0, by omega⟩, 1)],
    sub.verts.map (fun p => (⟨p.1.val + 2, by omega⟩, p.2.rev)),
    (⟨0, by omega⟩, 2), (⟨1, by omega⟩, 2), by simp [List.append_assoc], rfl, rfl, Or.inl rfl⟩

/-!  Strong induction building CornerPath for all m, n >= 2 -/

private lemma exists_cornerPath :
    ∀ s : ℕ, ∀ m n : ℕ, m + n = s → ∀ (hm : 2 ≤ m) (hn : 2 ≤ n)
      (u : GridDDD.Vertex m n), u ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) →
      Nonempty (CornerPath m n (by omega) (by omega) u) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro m n hsum hm hn u hu
    by_cases hm2 : m = 2
    · subst hm2
      exact ⟨path2xN n hn u hu⟩
    · by_cases hn2 : n = 2
      · subst hn2
        have hu' : (u.2, u.1) ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h =>
          hu (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        exact ⟨transposeCornerPath (by omega) (by omega) u (path2xN m hm (u.2, u.1) hu')
          (fun h => by omega)⟩
      · have hm3 : 3 ≤ m := by omega
        have hn3 : 3 ≤ n := by omega
        by_cases h33 : m = 3 ∧ n = 3
        · rcases h33 with ⟨rfl, rfl⟩
          exact ⟨path3x3 u hu⟩
        · by_cases hbot : 4 ≤ m ∧ u.1.val < m - 2
          · obtain ⟨hm4, hr⟩ := hbot
            let u' : GridDDD.Vertex (m - 2) n := (⟨u.1.val, hr⟩, u.2)
            have hu' : u' ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h => by
              have h1 := congrArg (fun p : GridDDD.Vertex (m - 2) n => p.1.val) h
              have h2 := congrArg (fun p : GridDDD.Vertex (m - 2) n => p.2.val) h
              simp [u'] at h1 h2
              exact hu (Prod.ext (Fin.ext h1) (Fin.ext h2))
            obtain ⟨sub⟩ := ih (m - 2 + n) (by omega) (m - 2) n rfl (by omega) hn u' hu'
            obtain ⟨cp, _⟩ := exists_spliceBottom2 hm4 hn3 u hr sub
            exact ⟨cp⟩
          · by_cases hright : 4 ≤ n ∧ u.2.val < n - 2
            · obtain ⟨hn4, hc⟩ := hright
              let u' : GridDDD.Vertex (n - 2) m := (⟨u.2.val, hc⟩, u.1)
              have hu' : u' ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h => by
                have h1 := congrArg (fun p : GridDDD.Vertex (n - 2) m => p.1.val) h
                have h2 := congrArg (fun p : GridDDD.Vertex (n - 2) m => p.2.val) h
                simp [u'] at h1 h2
                exact hu (Prod.ext (Fin.ext h2) (Fin.ext h1))
              obtain ⟨sub⟩ := ih (n - 2 + m) (by omega) (n - 2) m rfl (by omega) hm u' hu'
              obtain ⟨cp, hre⟩ := exists_spliceBottom2 hn4 hm3 (u.2, u.1) hc sub
              exact ⟨transposeCornerPath (by omega) (by omega) u cp (fun _ => hre)⟩
            · by_cases hm4 : 4 ≤ m
              · have hr2 : 2 ≤ u.1.val := by omega
                by_cases hu20 : u.1.val = 2 ∧ u.2.val = 0
                · have hn3_eq : n = 3 := by omega
                  subst hn3_eq
                  have hu_eq : u = (⟨2, by omega⟩, ⟨0, by omega⟩) :=
                    Prod.ext (Fin.ext hu20.1) (Fin.ext hu20.2)
                  let t : GridDDD.Vertex (m - 2) 3 := (⟨0, by omega⟩, ⟨2, by omega⟩)
                  have ht : t ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h => by
                    have := congrArg (fun p : GridDDD.Vertex (m - 2) 3 => p.2.val) h
                    simp [t] at this
                  obtain ⟨sub⟩ := ih (m - 2 + 3) (by omega) (m - 2) 3 rfl (by omega) (by omega) t ht
                  rw [hu_eq]
                  exact ⟨topPeel3_20 hm4 sub⟩
                · let u' : GridDDD.Vertex (m - 2) n := (⟨u.1.val - 2, by omega⟩, u.2)
                  have hu' : u' ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := by
                    intro h; apply hu20
                    have h1 := congrArg (fun p : GridDDD.Vertex (m - 2) n => p.1.val) h
                    have h2 := congrArg (fun p : GridDDD.Vertex (m - 2) n => p.2.val) h
                    simp [u'] at h1 h2; omega
                  obtain ⟨sub⟩ := ih (m - 2 + n) (by omega) (m - 2) n rfl (by omega) hn u' hu'
                  exact ⟨topPeel hm4 hn u hr2 sub⟩
              · have hm3_eq : m = 3 := by omega
                have hn4 : 4 ≤ n := by omega
                have hc2 : 2 ≤ u.2.val := by omega
                subst hm3_eq
                by_cases hu02 : u.2.val = 2 ∧ u.1.val = 0
                · have hu_eq : u = (⟨0, by omega⟩, ⟨2, by omega⟩) :=
                    Prod.ext (Fin.ext hu02.2) (Fin.ext hu02.1)
                  let t : GridDDD.Vertex (n - 2) 3 := (⟨0, by omega⟩, ⟨2, by omega⟩)
                  have ht : t ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h => by
                    have := congrArg (fun p : GridDDD.Vertex (n - 2) 3 => p.2.val) h
                    simp [t] at this
                  obtain ⟨sub⟩ := ih (n - 2 + 3) (by omega) (n - 2) 3 rfl (by omega) (by omega) t ht
                  rw [hu_eq]
                  exact ⟨transposeCornerPath (by omega) (by omega) (⟨0, by omega⟩, ⟨2, by omega⟩)
                    (topPeel3_20 hn4 sub) (fun _ => topPeel3_20_hasRightEdge3 hn4 sub)⟩
                · let u' : GridDDD.Vertex (n - 2) 3 := (⟨u.2.val - 2, by omega⟩, u.1)
                  have hu' : u' ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := by
                    intro h; apply hu02
                    have h1 := congrArg (fun p : GridDDD.Vertex (n - 2) 3 => p.1.val) h
                    have h2 := congrArg (fun p : GridDDD.Vertex (n - 2) 3 => p.2.val) h
                    simp [u'] at h1 h2; omega
                  obtain ⟨sub⟩ := ih (n - 2 + 3) (by omega) (n - 2) 3 rfl (by omega) (by omega) u' hu'
                  exact ⟨transposeCornerPath (by omega) (by omega) u
                    (topPeel hn4 (by omega) (u.2, u.1) hc2 sub)
                    (fun _ => topPeel_hasRightEdge3 hn4 (u.2, u.1) hc2 sub)⟩

/-!  Four-corner detour formula and main DDD theorem -/

private def cornerFormula (m n : ℕ) (pc pu : ℕ) : ℕ :=
  if (m * n) % 2 = 0 then
    if pc ≠ pu then m * n - 1 else m * n - 2
  else
    if pc = pu then m * n - 1 else m * n - 2

private lemma detour_origin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (u : GridDDD.Vertex m n) (hu : u ≠ (⟨0, by omega⟩, ⟨0, by omega⟩)) :
    GridDDD.detourDistance (⟨0, by omega⟩, ⟨0, by omega⟩) u =
      cornerFormula m n (vParity ((⟨0, by omega⟩ : Fin m), (⟨0, by omega⟩ : Fin n))) (vParity u) := by
  obtain ⟨cp⟩ := exists_cornerPath (m + n) m n rfl hm hn u hu
  rw [detourDistance_eq_of_cornerPath hm hn u cp]
  have h00 : vParity ((⟨0, by omega⟩ : Fin m), (⟨0, by omega⟩ : Fin n)) = 0 := rfl
  rw [h00]
  have hmn : 4 ≤ m * n := Nat.mul_le_mul hm hn
  have hpar_le : vParity u = 0 ∨ vParity u = 1 := by simp only [vParity]; omega
  simp only [cornerTargetVerts, cornerFormula]
  by_cases he : (m * n) % 2 = 0 <;> rcases hpar_le with hp | hp <;> simp [he, hp] <;> omega

private def isCorner {m n : ℕ} (c : GridDDD.Vertex m n) : Prop :=
  (c.1.val = 0 ∨ c.1.val = m - 1) ∧ (c.2.val = 0 ∨ c.2.val = n - 1)

private lemma detour_corner {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (c u : GridDDD.Vertex m n) (hc : isCorner c) (hcu : u ≠ c) :
    GridDDD.detourDistance c u = cornerFormula m n (vParity c) (vParity u) := by
  have hu1 := u.1.isLt
  have hu2 := u.2.isLt
  rcases hc with ⟨hc1 | hc1, hc2 | hc2⟩
  · have hc_eq : c = (⟨0, by omega⟩, ⟨0, by omega⟩) :=
      Prod.ext (Fin.ext hc1) (Fin.ext hc2)
    rw [hc_eq] at hcu ⊢; exact detour_origin hm hn u hcu
  · let e := gridHFlipIso m n
    have hec : e (⟨0, by omega⟩, ⟨0, by omega⟩) = c :=
      Prod.ext (Fin.ext hc1.symm) (Fin.ext (by simp [e, gridHFlipIso, Fin.val_rev, hc2]))
    have hne : e.symm u ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h =>
      hcu (by rw [← hec, ← h]; simp)
    have hdet := detourDistance_iso e (⟨0, by omega⟩, ⟨0, by omega⟩) (e.symm u)
    rw [hec, e.apply_symm_apply, detour_origin hm hn (e.symm u) hne] at hdet
    rw [hdet]
    simp only [cornerFormula, vParity, e, gridHFlipIso, RelIso.coe_fn_symm_mk,
      Equiv.coe_fn_symm_mk, Fin.val_rev, hc1, hc2]
    have hpar : (u.1.val + (n - (u.2.val + 1))) % 2 = ((0 + (n - 1)) % 2 + (u.1.val + u.2.val) % 2) % 2 := by
      omega
    have hmn : 4 ≤ m * n := Nat.mul_le_mul hm hn
    by_cases hev : (m * n) % 2 = 0 <;> simp only [hev, ↓reduceIte]
    · by_cases hsame : (n - 1) % 2 = (u.1.val + u.2.val) % 2 <;>
        by_cases hrev : (u.1.val + (n - (u.2.val + 1))) % 2 = 0 <;> simp [hsame, hrev] <;> omega
    · by_cases hsame : (n - 1) % 2 = (u.1.val + u.2.val) % 2 <;>
        by_cases hrev : (u.1.val + (n - (u.2.val + 1))) % 2 = 0 <;> simp [hsame, hrev] <;> omega
  · let e := gridVFlipIso m n
    have hec : e (⟨0, by omega⟩, ⟨0, by omega⟩) = c :=
      Prod.ext (Fin.ext (by simp [e, gridVFlipIso, Fin.val_rev, hc1])) (Fin.ext hc2.symm)
    have hne : e.symm u ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h =>
      hcu (by rw [← hec, ← h]; simp)
    have hdet := detourDistance_iso e (⟨0, by omega⟩, ⟨0, by omega⟩) (e.symm u)
    rw [hec, e.apply_symm_apply, detour_origin hm hn (e.symm u) hne] at hdet
    rw [hdet]
    simp only [cornerFormula, vParity, e, gridVFlipIso, RelIso.coe_fn_symm_mk,
      Equiv.coe_fn_symm_mk, Fin.val_rev, hc1, hc2]
    have hmn : 4 ≤ m * n := Nat.mul_le_mul hm hn
    by_cases hev : (m * n) % 2 = 0 <;> simp only [hev, ↓reduceIte]
    · by_cases hsame : (m - 1) % 2 = (u.1.val + u.2.val) % 2 <;>
        by_cases hrev : (m - (u.1.val + 1) + u.2.val) % 2 = 0 <;> simp [hsame, hrev] <;> omega
    · by_cases hsame : (m - 1) % 2 = (u.1.val + u.2.val) % 2 <;>
        by_cases hrev : (m - (u.1.val + 1) + u.2.val) % 2 = 0 <;> simp [hsame, hrev] <;> omega
  · let e := (gridVFlipIso m n).trans (gridHFlipIso m n)
    have hec : e (⟨0, by omega⟩, ⟨0, by omega⟩) = c :=
      Prod.ext (Fin.ext (by simp [e, gridVFlipIso, gridHFlipIso, Fin.val_rev, hc1]))
        (Fin.ext (by simp [e, gridVFlipIso, gridHFlipIso, Fin.val_rev, hc2]))
    have hne : e.symm u ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h =>
      hcu (by rw [← hec, ← h]; simp)
    have hdet := detourDistance_iso e (⟨0, by omega⟩, ⟨0, by omega⟩) (e.symm u)
    rw [hec, e.apply_symm_apply, detour_origin hm hn (e.symm u) hne] at hdet
    rw [hdet]
    simp only [cornerFormula, vParity, e, RelIso.trans_apply, RelIso.symm_trans_apply,
      gridVFlipIso, gridHFlipIso, RelIso.coe_fn_symm_mk, Equiv.coe_fn_symm_mk,
      Fin.val_rev, hc1, hc2]
    have hmn : 4 ≤ m * n := Nat.mul_le_mul hm hn
    by_cases hev : (m * n) % 2 = 0 <;> simp only [hev, ↓reduceIte]
    · by_cases hsame : (m - 1 + (n - 1)) % 2 = (u.1.val + u.2.val) % 2 <;>
        by_cases hrev : (m - (u.1.val + 1) + (n - (u.2.val + 1))) % 2 = 0 <;> simp [hsame, hrev] <;> omega
    · by_cases hsame : (m - 1 + (n - 1)) % 2 = (u.1.val + u.2.val) % 2 <;>
        by_cases hrev : (m - (u.1.val + 1) + (n - (u.2.val + 1))) % 2 = 0 <;> simp [hsame, hrev] <;> omega

private lemma exists_same_parity_in_card_ge3 {m n : ℕ}
    (S : Finset (GridDDD.Vertex m n)) (hcard : 3 ≤ S.card) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ vParity u = vParity v := by
  have hlt : (Finset.image (fun x : GridDDD.Vertex m n => vParity x) S).card < S.card := by
    have hsub : Finset.image (fun x : GridDDD.Vertex m n => vParity x) S ⊆ {0, 1} := by
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, _, rfl⟩
      simp only [vParity, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hle : (Finset.image (fun x : GridDDD.Vertex m n => vParity x) S).card ≤ 2 :=
      (Finset.card_le_card hsub).trans (by decide)
    omega
  obtain ⟨u, hu, v, hv, huv, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun _ hx => Finset.mem_image_of_mem _ hx)
  exact ⟨u, hu, v, hv, huv, heq⟩

private lemma exists_two_same_parity_corners {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ c₁ c₂ : GridDDD.Vertex m n,
      isCorner c₁ ∧ isCorner c₂ ∧ c₁ ≠ c₂ ∧ vParity c₁ = vParity c₂ := by
  let c00 : GridDDD.Vertex m n := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let c01 : GridDDD.Vertex m n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  let c10 : GridDDD.Vertex m n := (⟨m - 1, by omega⟩, ⟨0, by omega⟩)
  let c11 : GridDDD.Vertex m n := (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
  by_cases hn_odd : n % 2 = 1
  · refine ⟨c00, c01, ⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inl rfl, Or.inr rfl⟩, ?_, ?_⟩
    · intro h; have := congrArg (fun p : GridDDD.Vertex m n => p.2.val) h; simp [c00, c01] at this; omega
    · simp [c00, c01, vParity]; omega
  · by_cases hm_odd : m % 2 = 1
    · refine ⟨c00, c10, ⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inr rfl, Or.inl rfl⟩, ?_, ?_⟩
      · intro h; have := congrArg (fun p : GridDDD.Vertex m n => p.1.val) h; simp [c00, c10] at this; omega
      · simp [c00, c10, vParity]; omega
    · refine ⟨c00, c11, ⟨Or.inl rfl, Or.inl rfl⟩, ⟨Or.inr rfl, Or.inr rfl⟩, ?_, ?_⟩
      · intro h; have := congrArg (fun p : GridDDD.Vertex m n => p.1.val) h; simp [c00, c11] at this; omega
      · simp [c00, c11, vParity]; omega

private lemma not_isDDD_of_card_ge3 {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (S : Finset (GridDDD.Vertex m n)) (hcard : 3 ≤ S.card) :
    ¬ GridDDD.IsDDD S := by
  intro ⟨_, hne_univ, hddd⟩
  by_cases hall : ∀ c : GridDDD.Vertex m n, isCorner c → c ∈ S
  · -- All 4 corners are in S; pick any w ∉ S and two same-parity corners!
    have hex : ∃ w : GridDDD.Vertex m n, w ∉ S := by
      by_contra h
      push_neg at h
      exact hne_univ (Finset.eq_univ_of_forall h)
    obtain ⟨w, hw⟩ := hex
    obtain ⟨c₁, c₂, hc₁, hc₂, hne, hpar⟩ := exists_two_same_parity_corners hm hn
    have hc₁S := hall c₁ hc₁
    have hc₂S := hall c₂ hc₂
    have hwc₁ : w ≠ c₁ := fun h => hw (h ▸ hc₁S)
    have hwc₂ : w ≠ c₂ := fun h => hw (h ▸ hc₂S)
    have heq : GridDDD.detourDistance w c₁ = GridDDD.detourDistance w c₂ := by
      rw [detourDistance_symm w c₁, detourDistance_symm w c₂,
        detour_corner hm hn c₁ w hc₁ hwc₁, detour_corner hm hn c₂ w hc₂ hwc₂, hpar]
    exact hddd w hw c₁ hc₁S c₂ hc₂S hne heq
  · push_neg at hall
    obtain ⟨c, hc, hcS⟩ := hall
    obtain ⟨u, huS, v, hvS, huv, hpar⟩ := exists_same_parity_in_card_ge3 S hcard
    have huc : u ≠ c := fun h => hcS (h ▸ huS)
    have hvc : v ≠ c := fun h => hcS (h ▸ hvS)
    have heq : GridDDD.detourDistance c u = GridDDD.detourDistance c v := by
      rw [detour_corner hm hn c u hc huc, detour_corner hm hn c v hc hvc, hpar]
    exact hddd c hcS u huS v hvS huv heq

private lemma opp_pair_isDDD {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (u v : GridDDD.Vertex m n) (hpar : vParity u ≠ vParity v) :
    GridDDD.IsDDD ({u, v} : Finset (GridDDD.Vertex m n)) := by
  have huv : u ≠ v := fun h => hpar (h ▸ rfl)
  refine ⟨by simp, ?_, ?_⟩
  · intro huniv
    have hcard : ({u, v} : Finset (GridDDD.Vertex m n)).card = Fintype.card (GridDDD.Vertex m n) := by
      rw [huniv]; exact Finset.card_univ
    rw [Finset.card_pair huv] at hcard
    have hmn : Fintype.card (GridDDD.Vertex m n) = m * n := by simp [GridDDD.Vertex]
    have hge : 4 ≤ m * n := Nat.mul_le_mul hm hn
    omega
  · intro w _ a ha b hb hab heq
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hmod := congrArg (· % 2) heq
    rw [detourDistance_parity w a, detourDistance_parity w b] at hmod
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · simp only [vParity] at hpar hmod; omega
    · simp only [vParity] at hpar hmod; omega
    · exact hab rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro m n hm hn
  have h2_mem : 2 ∈ GridDDD.maximalOrders m n := by
    let u0 : GridDDD.Vertex m n := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let u1 : GridDDD.Vertex m n := (⟨0, by omega⟩, ⟨1, by omega⟩)
    have hpar : vParity u0 ≠ vParity u1 := by simp [u0, u1, vParity]
    have huv : u0 ≠ u1 := fun h => hpar (h ▸ rfl)
    refine ⟨{u0, u1}, ⟨opp_pair_isDDD hm hn u0 u1 hpar, ?_⟩, Finset.card_pair huv⟩
    intro T hT hsub
    by_contra hnot
    have hssub : ({u0, u1} : Finset (GridDDD.Vertex m n)) ⊂ T :=
      lt_of_le_of_ne hsub (fun heq => hnot (heq ▸ le_rfl))
    have hlt : ({u0, u1} : Finset (GridDDD.Vertex m n)).card < T.card :=
      Finset.card_lt_card hssub
    rw [Finset.card_pair huv] at hlt
    exact not_isDDD_of_card_ge3 hm hn T (by omega) hT
  have hall_eq2 : ∀ k ∈ GridDDD.maximalOrders m n, k = 2 := by
    rintro k ⟨S, ⟨hS_ddd, hS_max⟩, rfl⟩
    have hcard_pos : 0 < S.card := Finset.card_pos.mpr hS_ddd.1
    have hcard_le2 : S.card ≤ 2 := by
      by_contra hgt
      exact not_isDDD_of_card_ge3 hm hn S (by omega) hS_ddd
    have hcard_ne1 : S.card ≠ 1 := by
      intro h1
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      let v : GridDDD.Vertex m n :=
        if vParity u = 0 then (⟨0, by omega⟩, ⟨1, by omega⟩)
        else (⟨0, by omega⟩, ⟨0, by omega⟩)
      have hpar : vParity u ≠ vParity v := by
        simp only [v]; split_ifs with h0
        · rw [h0]; simp [vParity]
        · simp only [vParity] at h0 ⊢; omega
      have huv : u ≠ v := fun h => hpar (h ▸ rfl)
      have hpair_ddd := opp_pair_isDDD hm hn u v hpar
      have hsub : ({u} : Finset (GridDDD.Vertex m n)) ⊆ {u, v} := by simp
      have hback : ({u, v} : Finset (GridDDD.Vertex m n)) ⊆ {u} := hS_max hpair_ddd hsub
      have hv_in : v ∈ ({u} : Finset (GridDDD.Vertex m n)) := hback (by simp)
      simp at hv_in
      exact huv hv_in.symm
    omega
  refine ⟨⟨h2_mem, fun k hk => by rw [hall_eq2 k hk]⟩,
          ⟨h2_mem, fun k hk => by rw [hall_eq2 k hk]⟩⟩
