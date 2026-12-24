import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Core definitions for Turán exponents of layered graphs

Faithful definitions of layered graphs `C_{r,d}`, anchor-enlarged graphs `H^+`,
non-induced subgraph freeness, `ex(n, H)`, `z(a, b; F)`, degeneracy, girth,
the binary-alphabet incidence rule, selectors, regular distributions, finite
Bernoulli thinning weights, the subclass `L_r`, and double copies `D_{r,g}`
from *Turán exponents of layered graphs with bounded parent sets*.
-/

namespace Layered

/-- Non-induced subgraph freeness: no injective graph homomorphism `H → G`. -/
def IsHFree {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  IsEmpty (H.Copy G)

/-- Turán number `ex(n, H)`: maximum number of edges in a simple `H`-free graph
    on `Fin n`. -/
noncomputable def extremalNumber {W : Type*} (n : ℕ) (H : SimpleGraph W) : ℕ :=
  sSup { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree H G ∧ G.edgeSet.ncard = m }

/-- Explicit two-part bipartite graph on `V₁` and `V₂`. -/
structure BipGraph (V₁ V₂ : Type*) where
  adj : V₁ → V₂ → Prop

/-- Underlying simple graph on `V₁ ⊕ V₂`. -/
def BipGraph.toSimpleGraph {V₁ V₂ : Type*} (G : BipGraph V₁ V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj
    | Sum.inl u, Sum.inr v => G.adj u v
    | Sum.inr v, Sum.inl u => G.adj u v
    | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h⟩

/-- Number of edges of a bipartite graph. -/
noncomputable def BipGraph.edgeCount {V₁ V₂ : Type*} (G : BipGraph V₁ V₂) : ℕ :=
  { p : V₁ × V₂ | G.adj p.1 p.2 }.ncard

/-- Zarankiewicz number `z(a, b; F)` forbidding every copy of `F` in either orientation. -/
noncomputable def zarankiewicz {W : Type*} (a b : ℕ) (F : SimpleGraph W) : ℕ :=
  sSup { m : ℕ | ∃ G : BipGraph (Fin a) (Fin b), IsHFree F G.toSimpleGraph ∧ G.edgeCount = m }

/-- Proper 2-colourability. -/
def IsBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Minimum degree is at least `r`. -/
def MinDegGe {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ v : V, r ≤ (G.neighborSet v).ncard

/-- Minimum degree is exactly `r`. -/
def MinDegEq {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  MinDegGe G r ∧ ∃ v : V, (G.neighborSet v).ncard = r

/-- Maximum degree is at most `Δ`. -/
def MaxDegLe {V : Type*} (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∀ v : V, (G.neighborSet v).ncard ≤ Δ

/-- A graph is `r`-degenerate if every nonempty finite induced subgraph has a vertex
    of degree at most `r`. -/
def IsDegenerate {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, ((G.neighborSet v) ∩ (S : Set V)).ncard ≤ r

/-- Exact degeneracy equal to `r`. -/
def DegeneracyEq {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  IsDegenerate G r ∧ ∀ r' : ℕ, r' < r → ¬ IsDegenerate G r'

/-- Girth is at least `g` (vacuously true for acyclic graphs). -/
def GirthAtLeast {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → g ≤ p.length

/-- A graph with disjoint layers `L_0, ..., L_d`, edges only between consecutive layers,
    specified by the parent finset of each vertex in `L_{i+1}` inside `L_i`. -/
structure LayeredGraph (d : ℕ) where
  sz : Fin (d + 1) → ℕ
  parents : (i : Fin d) → Fin (sz i.succ) → Finset (Fin (sz i.castSucc))

/-- Vertex type of a layered graph. -/
abbrev LayeredGraph.Vert {d : ℕ} (H : LayeredGraph d) :=
  Σ i : Fin (d + 1), Fin (H.sz i)

/-- Underlying adjacency of a layered graph between consecutive layers. -/
def LayeredGraph.Adj {d : ℕ} (H : LayeredGraph d) : H.Vert → H.Vert → Prop
  | ⟨i, x⟩, ⟨j, y⟩ =>
      (∃ (k : Fin d) (hi : i = k.castSucc) (hj : j = k.succ),
        (cast (congrArg (fun t => Fin (H.sz t)) hi) x) ∈
          H.parents k (cast (congrArg (fun t => Fin (H.sz t)) hj) y)) ∨
      (∃ (k : Fin d) (hi : i = k.succ) (hj : j = k.castSucc),
        (cast (congrArg (fun t => Fin (H.sz t)) hj) y) ∈
          H.parents k (cast (congrArg (fun t => Fin (H.sz t)) hi) x))

/-- Underlying simple graph of a layered graph. -/
def LayeredGraph.toSimpleGraph {d : ℕ} (H : LayeredGraph d) : SimpleGraph H.Vert where
  Adj := H.Adj
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩ (⟨k, hi, hj, h⟩ | ⟨k, hi, hj, h⟩)
    · exact Or.inr ⟨k, hj, hi, h⟩
    · exact Or.inl ⟨k, hj, hi, h⟩⟩
  loopless := ⟨by
    rintro ⟨i, x⟩ (⟨k, hi, hj, _⟩ | ⟨k, hi, hj, _⟩) <;>
    · have h := congrArg Fin.val (hi.symm.trans hj); simp at h⟩

/-- Membership in `C_{r, d}`: every vertex outside `L_0` has at most `r` parents. -/
def LayeredGraph.InClass {d : ℕ} (r : ℕ) (H : LayeredGraph d) : Prop :=
  ∀ (i : Fin d) (w : Fin (H.sz i.succ)), (H.parents i w).card ≤ r

/-- Exact `r` parents per vertex outside `L_0`. -/
def LayeredGraph.InClassExact {d : ℕ} (r : ℕ) (H : LayeredGraph d) : Prop :=
  ∀ (i : Fin d) (w : Fin (H.sz i.succ)), (H.parents i w).card = r

/-- Level-dependent parent bounds `rb i` on layer `i + 1`. -/
def LayeredGraph.HasParentBounds {d : ℕ} (rb : Fin d → ℕ) (H : LayeredGraph d) : Prop :=
  ∀ (i : Fin d) (w : Fin (H.sz i.succ)), (H.parents i w).card ≤ rb i

/-- Adjusted parent bound `s_i = r_i + 1_{i ≥ 2} + 1_{i < d}` (with `r_0 = 0`). -/
def adjBound {d : ℕ} (rb : Fin d → ℕ) (i : Fin (d + 1)) : ℕ :=
  (if h0 : 0 < i.val then rb ⟨i.val - 1, by omega⟩ else 0) +
  (if 2 ≤ i.val then 1 else 0) +
  (if i.val < d then 1 else 0)

/-- Maximum adjusted parent bound on even (resp. odd) layers. -/
def evenAdjMax {d : ℕ} (rb : Fin d → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (d + 1) => i.val % 2 = 0).sup (adjBound rb)

def oddAdjMax {d : ℕ} (rb : Fin d → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin (d + 1) => i.val % 2 = 1).sup (adjBound rb)

/-- Vertex type of the anchor-enlarged graph `H^+`: `Sum.inl i` is the anchor added
    to layer `i + 1` (`0 ≤ i < d`), and `Sum.inr v` is an original vertex. -/
abbrev LayeredGraph.PlusVert {d : ℕ} (H : LayeredGraph d) :=
  Fin d ⊕ H.Vert

/-- Layer index (`0 .. d`) of a vertex in `H^+`. -/
def LayeredGraph.plusLayer {d : ℕ} {H : LayeredGraph d} : H.PlusVert → Fin (d + 1)
  | Sum.inl i => i.succ
  | Sum.inr ⟨i, _⟩ => i

/-- Anchor-enlarged simple graph `H^+` (Section 2). -/
def LayeredGraph.plusGraph {d : ℕ} (H : LayeredGraph d) : SimpleGraph H.PlusVert where
  Adj u v :=
    match u, v with
    | Sum.inr x, Sum.inr y => H.Adj x y
    | Sum.inl i, w =>
        i.succ.val + 1 = (H.plusLayer w).val ∨ (H.plusLayer w).val + 1 = i.succ.val
    | Sum.inr x, Sum.inl i =>
        i.succ.val + 1 = (H.plusLayer (Sum.inr x)).val ∨
          (H.plusLayer (Sum.inr x)).val + 1 = i.succ.val
  symm := ⟨by
    rintro (i | x) (j | y) h
    · simpa [LayeredGraph.plusLayer, Fin.val_succ, eq_comm, or_comm] using h
    · exact h
    · exact h
    · exact H.toSimpleGraph.symm.symm _ _ h⟩
  loopless := ⟨by
    rintro (i | x) h
    · simp [LayeredGraph.plusLayer] at h
    · exact H.toSimpleGraph.loopless.irrefl x h⟩

/-- An oriented copy of `H^+` in a bipartite graph `G` places even layers in `V₁`
    and odd layers in `V₂`. -/
def IsOrientedPlusCopy {d : ℕ} {V₁ V₂ : Type*} (H : LayeredGraph d) (G : BipGraph V₁ V₂)
    (φ : H.plusGraph.Copy G.toSimpleGraph) : Prop :=
  ∀ u : H.PlusVert,
    if (H.plusLayer u).val % 2 = 0 then (∃ a, φ u = Sum.inl a) else (∃ b, φ u = Sum.inr b)

/-- Binary alphabet `A = F_2^k × F_2` (Section 3). -/
abbrev Alpha (k : ℕ) := (Fin k → Bool) × Bool

/-- Dot product modulo 2 on `F_2^k`. -/
def boolDot {k : ℕ} (x y : Fin k → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i : Fin k => x i = true ∧ y i = true).card)

/-- Binary-alphabet incidence rule `(x, a) ~ (y, b) ↔ a + b = x · y` in `F_2`. -/
def alphaAdj {k : ℕ} (u v : Alpha k) : Prop :=
  xor u.2 v.2 = boolDot u.1 v.1

instance instDecidableAlphaAdj {k : ℕ} (u v : Alpha k) : Decidable (alphaAdj u v) :=
  inferInstanceAs (Decidable (xor u.2 v.2 = boolDot u.1 v.1))

/-- A selector on `A` is the graph of a Boolean function `F_2^k → F_2`. -/
abbrev Selector (k : ℕ) := (Fin k → Bool) → Bool

/-- Cost `φ_S(T) = log_2 max(1, |S ∩ N(T)|)` (Section 3). -/
noncomputable def selectorPhi {k r : ℕ} (f : Selector k) (T : Fin r → Alpha k) : ℝ :=
  Real.logb 2 (max 1
    ((Finset.univ.filter fun y : Fin k → Bool => ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ))

/-- Finite probability distribution on a `Fintype`. -/
def IsProbDist {α : Type*} [Fintype α] (μ : α → ℝ) : Prop :=
  (∀ a : α, 0 ≤ μ a) ∧ ∑ a : α, μ a = 1

/-- Regular distribution on `Alpha k`: total mass on vectors `x` with
    `μ(x, 0) + μ(x, 1) > 2^(-k/2)` is at most `η`. -/
noncomputable def IsRegularDist {k : ℕ} (η : ℝ) (μ : Alpha k → ℝ) : Prop :=
  IsProbDist μ ∧
    open Classical in
    ∑ x ∈ Finset.univ.filter (fun x : Fin k → Bool =>
        (2 : ℝ) ^ (-(k : ℝ) / 2) < μ (x, false) + μ (x, true)),
      (μ (x, false) + μ (x, true)) ≤ η

/-- Product Bernoulli weight on Boolean indicators over a finite index set. -/
def bernoulliWeight {α : Type*} [Fintype α] (p : ℝ) (S : α → Bool) : ℝ :=
  ∏ a : α, if S a then p else 1 - p

/-- Product-host adjacency on words in `(Alpha k)^m`. -/
def wordAdj {k m : ℕ} (u v : Fin m → Alpha k) : Prop :=
  ∀ c : Fin m, alphaAdj (u c) (v c)

/-- Realization of the thinned product bipartite host given indicator vectors `SX, SY`. -/
def thinnedProductGraph {k m : ℕ} (SX SY : (Fin m → Alpha k) → Bool) :
    BipGraph { u : Fin m → Alpha k // SX u = true } { v : Fin m → Alpha k // SY v = true } where
  adj u v := wordAdj u.1 v.1

/-- Complete subset tower `T_{r, d}(l)` (Section 5.1). -/
def towerSz (r l : ℕ) : ℕ → ℕ
  | 0 => l
  | n + 1 => (towerSz r l n).choose r

end Layered
