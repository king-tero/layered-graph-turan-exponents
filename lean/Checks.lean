import Layered

/-!
# Signature and axiom verification for `Layered`

Included in `defaultTargets` so every build verifies both the exact top-level
statement types of all twelve paper claims (plus key supporting results) against
`Layered.Defs` and that every exported theorem depends solely on the three
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

open Filter Layered

-- Exact top-level statement signatures:

-- Claim 1: rectangular_embedding (Theorem `rect`, eq. (A4))
example :
    ∀ {d : ℕ}, 2 ≤ d → ∀ (rb : Fin d → ℕ), (∀ i, 1 ≤ rb i) →
      ∀ (H : LayeredGraph d), H.HasParentBounds rb →
        ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℕ) (G : BipGraph (Fin a) (Fin b)),
          (¬ ∃ φ : H.plusGraph.Copy G.toSimpleGraph, IsOrientedPlusCopy H G φ) →
          (G.edgeCount : ℝ) ≤
            C * ((b : ℝ) * (a : ℝ) ^ (1 - 1 / (evenAdjMax rb : ℝ)) +
                 (a : ℝ) * (b : ℝ) ^ (1 - 1 / (oddAdjMax rb : ℝ))) :=
  @Layered.theorem_rect

-- Claim 2: layered_upper (Theorem `upper`)
example :
    ∀ (r : ℕ), 2 ≤ r →
      (∀ H : LayeredGraph 2, H.InClass r →
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H.toSimpleGraph : ℝ) ≤
          C * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 1))) ∧
      (∀ (d : ℕ), 3 ≤ d → ∀ H : LayeredGraph d, H.InClass r →
        ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H.toSimpleGraph : ℝ) ≤
          C * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 2))) :=
  @Layered.theorem_upper

-- Claim 3: selector_bound (Lemma `alphabet`, eq. (L5))
example :
    ∀ (r : ℕ), 1 ≤ r → ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 →
      ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        ∀ (μ : Fin r → Alpha k → ℝ),
          (∀ j : Fin r, IsRegularDist (δ / (32 * ((r : ℝ) + 1) ^ 2)) (μ j)) →
          ∀ f : Selector k,
            ∑ T : Fin r → Alpha k, (∏ j : Fin r, μ j (T j)) * selectorPhi f T ≤
              (k + 1 : ℝ) - ((r : ℝ) + 1) + δ / 16 +
                (r : ℝ) * ((r : ℝ) + 1) * (δ / (32 * ((r : ℝ) + 1) ^ 2)) :=
  @Layered.lemma_alphabet

-- Claim 4: empirical_regular (Lemma `regular`)
example :
    ∀ (k : ℕ), 1 ≤ k → ∀ (η : ℝ), 0 < η → η < 1 / 2 →
      ∀ (β : ℝ), 0 < β → β < (k + 1 : ℝ) → β + 4 < η ^ 2 * (k : ℝ) / 2 →
      ∃ l₀ : ℕ, 1 ≤ l₀ ∧ ∀ l : ℕ, l₀ ≤ l →
        ∀ ε' : ℝ, 0 < ε' → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
          open Classical in
          (∑ SX ∈ Finset.univ.filter (fun SX : (Fin m → Alpha k) → Bool =>
              ∃ L : Fin l → Fin m → Alpha k,
                Function.Injective L ∧ (∀ i, SX (L i) = true) ∧ ¬ IsEmpRegularList η L),
            bernoulliWeight ((2 : ℝ) ^ ((β - (k + 1 : ℝ)) * (m : ℝ))) SX) ≤ ε' :=
  @Layered.lemma_regular

-- Claim 5: product_avoidance (Lemma `criterion`)
example :
    ∀ (r : ℕ), 1 ≤ r → ∀ (δ β : ℝ), 0 < δ → δ < 1 / 2 → 0 < β →
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∃ l₀ : ℕ, 1 ≤ l₀ ∧ ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
          binEnt τ + (k + 1 : ℝ) * τ ≤ δ / 16 →
          ∀ H : StructureL_r r, l₀ ≤ H.l → 1 ≤ H.M →
            β * (r : ℝ) * (H.l : ℝ) + (2 : ℝ) ^ k ≤ δ * (H.M : ℝ) / 8 →
            H.Prop1 k δ → H.Prop2 k τ →
            Tendsto (fun m : ℕ =>
              open Classical in
              ∑ SX : (Fin m → Alpha k) → Bool, ∑ SY : (Fin m → Alpha k) → Bool,
                if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy
                      (thinnedProductGraph SX SY).toSimpleGraph,
                    IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ then
                  bernoulliWeight ((2 : ℝ) ^ ((β - (k + 1 : ℝ)) * (m : ℝ))) SX *
                    bernoulliWeight ((2 : ℝ) ^ ((((r : ℝ) + 1) - δ - (k + 1 : ℝ)) * (m : ℝ))) SY
                else 0) atTop (nhds 0) :=
  @Layered.lemma_criterion

-- Claim 6: three_layer_lower (Theorem `lower`)
example :
    ∀ (r : ℕ), 2 ≤ r → ∀ (ε : ℝ), 0 < ε →
      ∃ C : ℕ, ∀ g : ℕ, 3 ≤ g →
        ∃ H : LayeredGraph 2,
          H.InClassExact r ∧ H.toSimpleGraph.Connected ∧
          MinDegEq H.toSimpleGraph r ∧ DegeneracyEq H.toSimpleGraph r ∧
          GirthAtLeast H.toSimpleGraph g ∧ MaxDegLe H.toSimpleGraph C ∧
          Fintype.card H.Vert ≤ C ^ g ∧
          ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
            c * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 1) - ε) ≤
              (extremalNumber n H.toSimpleGraph : ℝ) :=
  @Layered.theorem_lower

-- Claim 7: three_layer_supremum (Section 1 display)
example :
    ∀ (r g : ℕ), 2 ≤ r → 3 ≤ g →
      sSup { x : ℝ | ∃ H : LayeredGraph 2, inClass3 r g H ∧
        x = liminf (fun n : ℕ => logEx n H.toSimpleGraph) atTop } =
        2 - 1 / ((r : ℝ) + 1) ∧
      sSup { x : ℝ | ∃ H : LayeredGraph 2, inClass3 r g H ∧
        x = limsup (fun n : ℕ => logEx n H.toSimpleGraph) atTop } =
        2 - 1 / ((r : ℝ) + 1) :=
  @Layered.three_layer_supremum

-- Claim 8: both_orientations (Corollary `rectangle`)
example :
    ∀ (r g : ℕ), 2 ≤ r → 3 ≤ g → ∀ (lam : ℝ), 1 ≤ lam →
      sSup { x : ℝ | ∃ (H : StructureL_r r) (v₀ : Fin H.M), IsInD r g H v₀ ∧
        x = liminf (fun N : ℕ =>
          Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ))
          atTop } = lam + 1 - 1 / ((r : ℝ) + 1) ∧
      sSup { x : ℝ | ∃ (H : StructureL_r r) (v₀ : Fin H.M), IsInD r g H v₀ ∧
        x = limsup (fun N : ℕ =>
          Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ))
          atTop } = lam + 1 - 1 / ((r : ℝ) + 1) :=
  @Layered.corollary_rectangle

-- Claim 9: degree_constraint (Theorem `degree`, eq. (BB1) + asymptotic (1-ε)/8)
example :
    (∃ K : ℕ, 1 ≤ K ∧ ∀ (r g l : ℕ), 2 ≤ r → 3 ≤ g → 1 ≤ l → l ≤ r →
      ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
        H.Connected ∧ IsBipartite H ∧ MinDegEq H r ∧ DegeneracyEq H r ∧
        GirthAtLeast H g ∧ MaxDegLe H (2 * r + l) ∧ N ≤ (K * r) ^ (K * g) ∧
        ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          c₀ * (n : ℝ) ^ (2 - 1 / (r : ℝ) + ((l : ℝ) / ((r : ℝ) + (l : ℝ))) / (16 * (r : ℝ) ^ 2)) ≤
            (extremalNumber n H : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (K r₀ : ℕ), 1 ≤ K ∧ 2 ≤ r₀ ∧ ∀ (r g l : ℕ), r₀ ≤ r → 3 ≤ g → 1 ≤ l → l ≤ r →
        ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
          H.Connected ∧ IsBipartite H ∧ MinDegEq H r ∧ DegeneracyEq H r ∧
          GirthAtLeast H g ∧ MaxDegLe H (2 * r + l) ∧ N ≤ (K * r) ^ (K * g) ∧
          ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
            c₀ * (n : ℝ) ^ (2 - 1 / (r : ℝ) +
              (1 - ε) * ((l : ℝ) / ((r : ℝ) + (l : ℝ))) / (8 * (r : ℝ) ^ 2)) ≤
              (extremalNumber n H : ℝ)) :=
  Layered.theorem_degree

-- Claim 10: subset_towers (Section 5.1, d = 2)
example :
    ∀ (r : ℕ), 2 ≤ r →
      Tendsto (fun l : ℕ =>
        liminf (fun n : ℕ => logEx n (subsetTower r 2 l).toSimpleGraph) atTop)
        atTop (nhds (2 - 1 / ((r : ℝ) + 1))) ∧
      Tendsto (fun l : ℕ =>
        limsup (fun n : ℕ => logEx n (subsetTower r 2 l).toSimpleGraph) atTop)
        atTop (nhds (2 - 1 / ((r : ℝ) + 1))) :=
  @Layered.subset_towers

-- Claim 11: tower_obstruction (Section 5.1, T_{2,2}(l) vs blown-up trees)
example :
    ∀ (r' l : ℕ), 2 ≤ r' → 2 * r' + 2 < l →
      ∀ {V ι : Type} [Fintype V] [Fintype ι]
        (G : SimpleGraph V) (T : SimpleGraph ι) (root : ι) (block : V → ι),
        HasTreeBlockDecomp G T r' root block →
        IsEmpty ((subsetTower 2 2 l).toSimpleGraph.Copy G) :=
  @Layered.tower_obstruction

-- Claim 12: sharp_with_anchors (Section 5, K_{r+1,t} / K_{r+2,t} containment + [ARS] conditional)
example :
    (∀ s : ℕ, 2 ≤ s → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ (2 - 1 / (s : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin s) (Fin ((s - 1).factorial + 1))) : ℝ)) →
    ∀ (r : ℕ), 2 ≤ r →
      (∃ H : LayeredGraph 2, H.InClass r ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 1)) ≤ (extremalNumber n H.plusGraph : ℝ)) ∧
      (∃ H : LayeredGraph 3, H.InClass r ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 2)) ≤ (extremalNumber n H.plusGraph : ℝ)) :=
  @Layered.sharp_with_anchors_of_norm_graph

-- Supporting results: non-layered 2-degenerate example & D_{r,g} properties
example :
    ∀ (m : ℕ), 2 ≤ m →
      (nonLayeredGraph m).Connected ∧ IsBipartite (nonLayeredGraph m) ∧
      MinDegEq (nonLayeredGraph m) 2 ∧ DegeneracyEq (nonLayeredGraph m) 2 ∧
      ∀ (d : ℕ) (H : LayeredGraph d), H.InClass m →
        IsEmpty ((nonLayeredGraph m).Copy H.toSimpleGraph) :=
  @Layered.non_layered_two_degenerate

-- Standard-axiom audit:

/-- info: 'Layered.theorem_rect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.theorem_rect

/-- info: 'Layered.theorem_rect_orig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.theorem_rect_orig

/-- info: 'Layered.theorem_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.theorem_upper

/-- info: 'Layered.isDegenerate_of_inClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.isDegenerate_of_inClass

/-- info: 'Layered.lemma_alphabet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.lemma_alphabet

/-- info: 'Layered.lemma_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.lemma_regular

/-- info: 'Layered.lemma_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.lemma_criterion

/-- info: 'Layered.theorem_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.theorem_lower

/-- info: 'Layered.three_layer_supremum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.three_layer_supremum

/-- info: 'Layered.doubleJoin_props' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.doubleJoin_props

/-- info: 'Layered.corollary_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.corollary_rectangle

/-- info: 'Layered.theorem_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.theorem_degree

/-- info: 'Layered.subset_towers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.subset_towers

/-- info: 'Layered.subset_towers_high_depth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.subset_towers_high_depth

/-- info: 'Layered.tower_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.tower_obstruction

/-- info: 'Layered.sharp_with_anchors_k_st' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.sharp_with_anchors_k_st

/-- info: 'Layered.sharp_with_anchors_of_norm_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.sharp_with_anchors_of_norm_graph

/-- info: 'Layered.non_layered_two_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Layered.non_layered_two_degenerate
