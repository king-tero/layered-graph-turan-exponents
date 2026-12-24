import Layered.Defs

/-!
# Upper bounds for Turán exponents of layered graphs (Section 2)

Proves:
- `isDegenerate_of_inClass`: every graph in `C_{r, d}` is `r`-degenerate.
- `max_cut_bipartite`: every finite simple graph contains a bipartite subgraph
  retaining at least half of its edges.
- `theorem_rect` (Theorem 3, `(A4)`): rectangular Zarankiewicz-type upper bound
  for oriented copies of the anchor-enlarged graph `H^+`, proved via the
  minimum-degree bipartite reduction (§2.1) and finite conditional resampling (§2.2–2.3).
- `theorem_rect_orig`: immediate restriction of `theorem_rect` to `H` itself.
- `theorem_upper` (Theorem 1): `ex(n, H) = O_H(n^{2 - 1/(r+1)})` for `H ∈ C_{r, 2}`
  and `ex(n, H) = O_H(n^{2 - 1/(r+2)})` for `H ∈ C_{r, d}` with `d ≥ 3`.
-/

namespace Layered

/-! ### Degeneracy of `C_{r, d}` and max-cut bipartite subgraph -/

/-- Every layered graph in `C_{r, d}` is `r`-degenerate: in any nonempty vertex subset,
    a vertex in the highest occupied layer has neighbours only among its parents. -/
theorem isDegenerate_of_inClass {d r : ℕ} (H : LayeredGraph d) (hH : H.InClass r) :
    IsDegenerate H.toSimpleGraph r := by
  classical
  intro S hS
  obtain ⟨⟨i, w⟩, hvw, hmax⟩ := Finset.exists_max_image S (fun v : H.Vert => v.1.val) hS
  refine ⟨⟨i, w⟩, hvw, ?_⟩
  cases i using Fin.cases with
  | zero =>
      have hempty : H.toSimpleGraph.neighborSet ⟨0, w⟩ ∩ (S : Set H.Vert) = ∅ := by
        ext ⟨j, u⟩
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hadj huS
        have hle := hmax ⟨j, u⟩ huS
        simp only [Fin.val_zero] at hle
        rcases hadj with ⟨k, hi, hj, _⟩ | ⟨k, hi, hj, _⟩
        · have h1 := congrArg Fin.val hi
          have h2 := congrArg Fin.val hj
          simp at h1 h2
          omega
        · have h1 := congrArg Fin.val hi
          simp at h1
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_le r
  | succ k =>
      let f : Fin (H.sz k.castSucc) → H.Vert := fun x => ⟨k.castSucc, x⟩
      have hsub : H.toSimpleGraph.neighborSet ⟨k.succ, w⟩ ∩ (S : Set H.Vert) ⊆
          (((H.parents k w).image f : Finset H.Vert) : Set H.Vert) := by
        rintro ⟨j, u⟩ ⟨hadj, huS⟩
        have hle := hmax ⟨j, u⟩ huS
        simp only [Finset.mem_coe, Finset.mem_image]
        rcases hadj with ⟨m, hi, hj, _⟩ | ⟨m, hi, hj, hmem⟩
        · have h1 := congrArg Fin.val hi
          have h2 := congrArg Fin.val hj
          simp at h1 h2 hle
          omega
        · have hm : m = k := Fin.succ_injective _ hi.symm
          subst hm
          subst hj
          exact ⟨u, hmem, rfl⟩
      calc
        (H.toSimpleGraph.neighborSet ⟨k.succ, w⟩ ∩ (S : Set H.Vert)).ncard
            ≤ (((H.parents k w).image f : Finset H.Vert) : Set H.Vert).ncard :=
              Set.ncard_le_ncard hsub
        _ = ((H.parents k w).image f).card := Set.ncard_coe_finset _
        _ ≤ (H.parents k w).card := Finset.card_image_le
        _ ≤ r := hH k w

private lemma card_filter_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun a => ¬ p a).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  trans ∑ _a ∈ s, 1
  · refine Finset.sum_congr rfl fun a _ => by split_ifs <;> omega
  · simp

/-- Every finite simple graph contains a bipartite subgraph with at least half as many edges. -/
theorem max_cut_bipartite {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ G' ≤ G, IsBipartite G' ∧ G.edgeSet.ncard ≤ 2 * G'.edgeSet.ncard := by
  classical
  let cutG : (V → Bool) → SimpleGraph V := fun c =>
    { Adj := fun u v => G.Adj u v ∧ c u ≠ c v
      symm := ⟨fun _ _ ⟨h, hc⟩ => ⟨G.symm.symm _ _ h, hc.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => G.loopless.irrefl _ h⟩ }
  have hsum :
      2 * ∑ c : V → Bool, (cutG c).edgeFinset.card =
        G.edgeFinset.card * Fintype.card (V → Bool) := by
    have h1 :
        ∑ c : V → Bool, (cutG c).edgeFinset.card =
          ∑ e ∈ G.edgeFinset,
            (Finset.univ.filter fun c : V → Bool => e ∈ (cutG c).edgeFinset).card := by
      have hsub : ∀ c : V → Bool, (cutG c).edgeFinset ⊆ G.edgeFinset := by
        intro c e he
        induction e using Sym2.ind with
        | _ u v =>
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cutG] at he ⊢
            exact he.1
      calc
        ∑ c : V → Bool, (cutG c).edgeFinset.card
            = ∑ c : V → Bool, ∑ e ∈ G.edgeFinset,
                if e ∈ (cutG c).edgeFinset then 1 else 0 := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (hsub c), Nat.cast_id]
        _ = ∑ e ∈ G.edgeFinset, ∑ c : V → Bool,
                if e ∈ (cutG c).edgeFinset then 1 else 0 := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
    rw [h1, Finset.mul_sum]
    have h2 : ∀ e ∈ G.edgeFinset,
        2 * (Finset.univ.filter fun c : V → Bool => e ∈ (cutG c).edgeFinset).card =
          Fintype.card (V → Bool) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
          simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          have huv : u ≠ v := G.ne_of_adj he
          have hfilt :
              (Finset.univ.filter fun c : V → Bool => s(u, v) ∈ (cutG c).edgeFinset) =
                (Finset.univ.filter fun c : V → Bool => c u ≠ c v) := by
            ext c
            simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, cutG, he]
          rw [hfilt]
          have hcompl :
              (Finset.univ.filter fun c : V → Bool => c u ≠ c v).card =
                (Finset.univ.filter fun c : V → Bool => ¬ c u ≠ c v).card := by
            refine Finset.card_bij (fun c _ => Function.update c u (!c u)) ?_ ?_ ?_
            · intro c hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc ⊢
              rw [Function.update_self, Function.update_of_ne huv.symm]
              cases hcu : c u <;> cases hcv : c v <;> simp_all
            · intro c₁ _ c₂ _ heq
              funext x
              by_cases hx : x = u
              · subst hx
                have := congrFun heq x
                simp only [Function.update_self] at this
                cases h1 : c₁ x <;> cases h2 : c₂ x <;> simp_all
              · have := congrFun heq x
                simpa [Function.update_of_ne hx] using this
            · intro c hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
              refine ⟨Function.update c u (!c u), ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [Function.update_self, Function.update_of_ne huv.symm]
                cases hcu : c u <;> cases hcv : c v <;> simp_all
              · funext x
                by_cases hx : x = u
                · subst hx; simp
                · simp [Function.update_of_ne hx]
          have htot := card_filter_split
            (s := (Finset.univ : Finset (V → Bool))) (p := fun c => c u ≠ c v)
          rw [Finset.card_univ] at htot
          omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  obtain ⟨c₀, _, hc₀⟩ := Finset.exists_max_image (Finset.univ : Finset (V → Bool))
    (fun c => (cutG c).edgeFinset.card) Finset.univ_nonempty
  refine ⟨cutG c₀, fun _ _ h => h.1, ⟨c₀, fun _ _ h => h.2⟩, ?_⟩
  have hle : ∑ c : V → Bool, (cutG c).edgeFinset.card ≤
      Fintype.card (V → Bool) * (cutG c₀).edgeFinset.card := by
    calc
      ∑ c : V → Bool, (cutG c).edgeFinset.card
          ≤ ∑ _c : V → Bool, (cutG c₀).edgeFinset.card :=
            Finset.sum_le_sum fun c hc => hc₀ c hc
      _ = Fintype.card (V → Bool) * (cutG c₀).edgeFinset.card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcard : G.edgeFinset.card ≤ 2 * (cutG c₀).edgeFinset.card := by
    have hpos : 0 < Fintype.card (V → Bool) := Fintype.card_pos
    nlinarith
  rwa [← SimpleGraph.coe_edgeFinset G, ← SimpleGraph.coe_edgeFinset (cutG c₀),
    Set.ncard_coe_finset, Set.ncard_coe_finset]

/-! ### Section 2.1: Minimum-degree bipartite reduction -/

private noncomputable def subEdges {V₁ V₂ : Type*} (G : BipGraph V₁ V₂)
    (S₁ : Finset V₁) (S₂ : Finset V₂) : ℕ :=
  open Classical in ((S₁ ×ˢ S₂).filter fun p => G.adj p.1 p.2).card

private lemma subEdges_univ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : BipGraph V₁ V₂) :
    subEdges G Finset.univ Finset.univ = G.edgeCount := by
  classical
  unfold subEdges BipGraph.edgeCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext p
  simp

private lemma subEdges_le {V₁ V₂ : Type*} (G : BipGraph V₁ V₂)
    (S₁ : Finset V₁) (S₂ : Finset V₂) :
    subEdges G S₁ S₂ ≤ S₁.card * S₂.card := by
  classical
  unfold subEdges
  calc
    ((S₁ ×ˢ S₂).filter fun p => G.adj p.1 p.2).card ≤ (S₁ ×ˢ S₂).card := Finset.card_filter_le _ _
    _ = S₁.card * S₂.card := Finset.card_product _ _

private lemma subEdges_erase_add {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (G : BipGraph V₁ V₂) (S₁ : Finset V₁) (S₂ : Finset V₂) {x : V₁} (hx : x ∈ S₁) :
    open Classical in
      subEdges G (S₁.erase x) S₂ + (S₂.filter fun y => G.adj x y).card = subEdges G S₁ S₂ := by
  classical
  unfold subEdges
  let E := (S₁ ×ˢ S₂).filter fun p => G.adj p.1 p.2
  have hsplit := card_filter_split E (fun p => p.1 ≠ x)
  have h1 : E.filter (fun p => p.1 ≠ x) = ((S₁.erase x) ×ˢ S₂).filter fun p => G.adj p.1 p.2 := by
    ext ⟨u, v⟩
    simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_erase]
    tauto
  have h2 : (E.filter fun p => ¬ p.1 ≠ x).card = (S₂.filter fun y => G.adj x y).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [E, Finset.mem_filter, Finset.mem_product, not_not] at hp ⊢
      exact ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hv
      simp only [Finset.mem_filter, not_not] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) hv
    · intro y hy
      simp only [Finset.mem_filter] at hy
      refine ⟨(x, y), ?_, rfl⟩
      simp [E, hx, hy.1, hy.2]
  rw [h1, h2] at hsplit
  exact hsplit

private lemma one_sub_sqrt_ge (A : ℝ) (hA : 1 ≤ A) :
    1 / (2 * A) ≤ 1 - Real.sqrt (1 - 1 / A) := by
  have hA0 : 0 < A := by linarith
  have hrhs : 0 ≤ 1 - 1 / (2 * A) := by
    have : 1 / (2 * A) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hsq : Real.sqrt (1 - 1 / A) ≤ 1 - 1 / (2 * A) := by
    rw [Real.sqrt_le_left hrhs]
    have : (1 - 1 / (2 * A)) ^ 2 - (1 - 1 / A) = 1 / (4 * A ^ 2) := by
      field_simp
      ring
    nlinarith [sq_nonneg A, div_nonneg zero_le_one (show 0 ≤ 4 * A ^ 2 by positivity)]
  linarith

private lemma minDeg_left_of_max {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G : BipGraph V₁ V₂)
    (S₁ : Finset V₁) (S₂ : Finset V₂) (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty)
    (hmax : ∀ T₁ : Finset V₁, T₁.Nonempty →
      (subEdges G T₁ S₂ : ℝ) / Real.sqrt ((T₁.card : ℝ) * (S₂.card : ℝ)) ≤
        (subEdges G S₁ S₂ : ℝ) / Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)))
    {x : V₁} (hx : x ∈ S₁) :
    open Classical in
      ((subEdges G S₁ S₂ : ℝ) / ((S₁.card : ℝ) * (S₂.card : ℝ))) * (S₂.card : ℝ) / 2 ≤
        ((S₂.filter fun y => G.adj x y).card : ℝ) := by
  classical
  set A : ℕ := S₁.card
  set B : ℕ := S₂.card
  set e : ℝ := (subEdges G S₁ S₂ : ℝ)
  set dx : ℝ := ((S₂.filter fun y => G.adj x y).card : ℝ)
  have hA1 : 1 ≤ A := Finset.one_le_card.mpr hS₁
  have hB1 : 1 ≤ B := Finset.one_le_card.mpr hS₂
  have hAr : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have hBr : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have he0 : 0 ≤ e := Nat.cast_nonneg _
  have hgoal_eq : e / ((A : ℝ) * (B : ℝ)) * (B : ℝ) / 2 = e / (2 * (A : ℝ)) := by
    field_simp
  rw [hgoal_eq]
  by_cases hAeq : A = 1
  · have hS1_eq : S₁ = {x} := Finset.card_eq_one.mp hAeq |>.elim fun y hy => by
      subst hy; simp only [Finset.mem_singleton] at hx; subst hx; rfl
    have hdx_eq : (S₂.filter fun y => G.adj x y).card = subEdges G S₁ S₂ := by
      have h := subEdges_erase_add G S₁ S₂ hx
      have her : S₁.erase x = ∅ := by simp [hS1_eq]
      have h0 : subEdges G ∅ S₂ = 0 := by simp [subEdges]
      rw [her, h0, zero_add] at h
      exact h
    have hdx_r : dx = e := by dsimp only [dx, e]; exact_mod_cast hdx_eq
    have hAr1 : (A : ℝ) = 1 := by exact_mod_cast hAeq
    rw [hdx_r, hAr1]
    linarith
  · have hA2 : 2 ≤ A := by omega
    have hne : (S₁.erase x).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      have hc := Finset.card_erase_of_mem hx
      rw [h0, Finset.card_empty] at hc
      omega
    have hc_er : ((S₁.erase x).card : ℝ) = (A : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hx, Nat.cast_sub hA1, Nat.cast_one]
    have hadd_r : (subEdges G (S₁.erase x) S₂ : ℝ) + dx = e := by
      dsimp only [dx, e]; exact_mod_cast subEdges_erase_add G S₁ S₂ hx
    have hstep := hmax (S₁.erase x) hne
    rw [hc_er] at hstep
    have hAm1 : 0 < (A : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA2
      linarith
    have hsq1 : 0 < Real.sqrt (((A : ℝ) - 1) * (B : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hsq2 : 0 < Real.sqrt ((A : ℝ) * (B : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hsq1] at hstep
    have hratio :
        Real.sqrt (((A : ℝ) - 1) * (B : ℝ)) / Real.sqrt ((A : ℝ) * (B : ℝ)) =
          Real.sqrt (1 - 1 / (A : ℝ)) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp
    have hle : e - dx ≤ e * Real.sqrt (1 - 1 / (A : ℝ)) := by
      calc
        e - dx = (subEdges G (S₁.erase x) S₂ : ℝ) := by linarith
        _ ≤ e / Real.sqrt ((A : ℝ) * (B : ℝ)) * Real.sqrt (((A : ℝ) - 1) * (B : ℝ)) := hstep
        _ = e * (Real.sqrt (((A : ℝ) - 1) * (B : ℝ)) / Real.sqrt ((A : ℝ) * (B : ℝ))) := by ring
        _ = e * Real.sqrt (1 - 1 / (A : ℝ)) := by rw [hratio]
    have hsqrt := one_sub_sqrt_ge (A : ℝ) hAr
    calc
      e / (2 * (A : ℝ)) = e * (1 / (2 * (A : ℝ))) := by ring
      _ ≤ e * (1 - Real.sqrt (1 - 1 / (A : ℝ))) := mul_le_mul_of_nonneg_left hsqrt he0
      _ ≤ dx := by linarith

private lemma minDeg_reduction {a b u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (G : BipGraph (Fin a) (Fin b)) (he : 1 ≤ G.edgeCount) :
    ∃ (S₁ : Finset (Fin a)) (S₂ : Finset (Fin b)),
      S₁.Nonempty ∧ S₂.Nonempty ∧
      let p : ℝ := (G.edgeCount : ℝ) / ((a : ℝ) * (b : ℝ))
      let ρ : ℝ := (subEdges G S₁ S₂ : ℝ) / ((S₁.card : ℝ) * (S₂.card : ℝ))
      0 < ρ ∧ ρ ≤ 1 ∧
      (a : ℝ) * p ^ u ≤ (S₁.card : ℝ) * ρ ^ u ∧
      (b : ℝ) * p ^ v ≤ (S₂.card : ℝ) * ρ ^ v ∧
      (open Classical in ∀ x ∈ S₁, ρ / 2 * (S₂.card : ℝ) ≤
        ((S₂.filter fun y => G.adj x y).card : ℝ)) ∧
      (open Classical in ∀ y ∈ S₂, ρ / 2 * (S₁.card : ℝ) ≤
        ((S₁.filter fun x => G.adj x y).card : ℝ)) := by
  classical
  have hedge_ex : { p : Fin a × Fin b | G.adj p.1 p.2 }.Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _)]
    exact he
  obtain ⟨⟨x₀, y₀⟩, _⟩ := hedge_ex
  have hu₁ : (Finset.univ : Finset (Fin a)).Nonempty := ⟨x₀, Finset.mem_univ _⟩
  have hu₂ : (Finset.univ : Finset (Fin b)).Nonempty := ⟨y₀, Finset.mem_univ _⟩
  let P₁ := (Finset.univ : Finset (Fin a)).powerset.filter Finset.Nonempty
  let P₂ := (Finset.univ : Finset (Fin b)).powerset.filter Finset.Nonempty
  let P := P₁ ×ˢ P₂
  have hP_ne : P.Nonempty := ⟨(Finset.univ, Finset.univ), by simp [P, P₁, P₂, hu₁, hu₂]⟩
  let obj : Finset (Fin a) × Finset (Fin b) → ℝ := fun S =>
    (subEdges G S.1 S.2 : ℝ) / Real.sqrt ((S.1.card : ℝ) * (S.2.card : ℝ))
  obtain ⟨⟨S₁, S₂⟩, hSmem, hSmax⟩ := Finset.exists_max_image P obj hP_ne
  simp only [P, P₁, P₂, Finset.mem_product, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and] at hSmem
  obtain ⟨hS₁, hS₂⟩ := hSmem
  refine ⟨S₁, S₂, hS₁, hS₂, ?_⟩
  dsimp only
  set A : ℝ := (S₁.card : ℝ)
  set B : ℝ := (S₂.card : ℝ)
  set ar : ℝ := (a : ℝ)
  set br : ℝ := (b : ℝ)
  set p : ℝ := (G.edgeCount : ℝ) / (ar * br)
  set ρ : ℝ := (subEdges G S₁ S₂ : ℝ) / (A * B)
  have hA0 : 0 < A := by dsimp only [A]; exact_mod_cast Finset.card_pos.mpr hS₁
  have hB0 : 0 < B := by dsimp only [B]; exact_mod_cast Finset.card_pos.mpr hS₂
  have hAa : A ≤ ar := by
    dsimp only [A, ar]; exact_mod_cast (Finset.card_le_univ S₁).trans_eq (Fintype.card_fin a)
  have hBb : B ≤ br := by
    dsimp only [B, br]; exact_mod_cast (Finset.card_le_univ S₂).trans_eq (Fintype.card_fin b)
  have ha0 : 0 < ar := lt_of_lt_of_le hA0 hAa
  have hb0 : 0 < br := lt_of_lt_of_le hB0 hBb
  have hp0 : 0 < p := div_pos (by exact_mod_cast he) (by positivity)
  have hρ1 : ρ ≤ 1 := by
    rw [div_le_one (by positivity)]
    dsimp only [A, B]; exact_mod_cast subEdges_le G S₁ S₂
  have hcomp := hSmax (Finset.univ, Finset.univ) (by simp [P, P₁, P₂, hu₁, hu₂])
  have hobj_full : obj (Finset.univ, Finset.univ) = p * Real.sqrt (ar * br) := by
    simp only [obj, subEdges_univ, Finset.card_univ, Fintype.card_fin]
    change (G.edgeCount : ℝ) / Real.sqrt (ar * br) =
      (G.edgeCount : ℝ) / (ar * br) * Real.sqrt (ar * br)
    rw [div_mul_eq_mul_div, div_eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
      mul_assoc, Real.mul_self_sqrt (by positivity)]
  have hobj_sub : obj (S₁, S₂) = ρ * Real.sqrt (A * B) := by
    change (subEdges G S₁ S₂ : ℝ) / Real.sqrt (A * B) =
      (subEdges G S₁ S₂ : ℝ) / (A * B) * Real.sqrt (A * B)
    rw [div_mul_eq_mul_div, div_eq_div_iff (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity),
      mul_assoc, Real.mul_self_sqrt (by positivity)]
  rw [hobj_full, hobj_sub] at hcomp
  have hsqAB : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (by positivity)
  have hpρ : p ≤ ρ := by
    have hsqle : Real.sqrt (A * B) ≤ Real.sqrt (ar * br) :=
      Real.sqrt_le_sqrt (mul_le_mul hAa hBb hB0.le ha0.le)
    nlinarith
  have hρ0 : 0 < ρ := lt_of_lt_of_le hp0 hpρ
  have hsq_ineq : p ^ 2 * (ar * br) ≤ ρ ^ 2 * (A * B) := by
    have h1 : (p * Real.sqrt (ar * br)) ^ 2 ≤ (ρ * Real.sqrt (A * B)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcomp 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
    exact h1
  have hu_ineq : ar * p ^ u ≤ A * ρ ^ u := by
    have h2 : ar * p ^ 2 ≤ A * ρ ^ 2 := by
      have hAB : ρ ^ 2 * (A * B) ≤ ρ ^ 2 * (A * br) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBb hA0.le) (sq_nonneg ρ)
      have : (ar * p ^ 2) * br ≤ (A * ρ ^ 2) * br := by linarith
      exact le_of_mul_le_mul_right this hb0
    have hpow : p ^ (u - 2) ≤ ρ ^ (u - 2) := pow_le_pow_left₀ hp0.le hpρ _
    have hmul := mul_le_mul h2 hpow (by positivity) (by positivity)
    have hsplit : u = 2 + (u - 2) := by omega
    conv_lhs => rw [hsplit, pow_add]
    conv_rhs => rw [hsplit, pow_add]
    linarith
  have hv_ineq : br * p ^ v ≤ B * ρ ^ v := by
    have h2 : br * p ^ 2 ≤ B * ρ ^ 2 := by
      have hAB : ρ ^ 2 * (A * B) ≤ ρ ^ 2 * (ar * B) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAa hB0.le) (sq_nonneg ρ)
      have : (br * p ^ 2) * ar ≤ (B * ρ ^ 2) * ar := by linarith
      exact le_of_mul_le_mul_right this ha0
    have hpow : p ^ (v - 2) ≤ ρ ^ (v - 2) := pow_le_pow_left₀ hp0.le hpρ _
    have hmul := mul_le_mul h2 hpow (by positivity) (by positivity)
    have hsplit : v = 2 + (v - 2) := by omega
    conv_lhs => rw [hsplit, pow_add]
    conv_rhs => rw [hsplit, pow_add]
    linarith
  have hdeg₁ : ∀ x ∈ S₁, ρ / 2 * B ≤ ((S₂.filter fun y => G.adj x y).card : ℝ) := by
    intro x hx
    have h := minDeg_left_of_max G S₁ S₂ hS₁ hS₂
      (fun T₁ hT₁ => hSmax (T₁, S₂) (by simp [P, P₁, P₂, hT₁, hS₂])) hx
    have heq : ρ / 2 * B = ρ * B / 2 := by ring
    rw [heq]
    exact h
  have hdeg₂ : ∀ y ∈ S₂, ρ / 2 * A ≤ ((S₁.filter fun x => G.adj x y).card : ℝ) := by
    intro y hy
    let Gf : BipGraph (Fin b) (Fin a) := ⟨fun y x => G.adj x y⟩
    have hflip : ∀ (T₂ : Finset (Fin b)) (T₁ : Finset (Fin a)), subEdges Gf T₂ T₁ = subEdges G T₁ T₂ := by
      intro T₂ T₁
      unfold subEdges
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · rintro ⟨v, u⟩ hp; simp only [Finset.mem_filter, Finset.mem_product, Gf] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · rintro ⟨v₁, u₁⟩ _ ⟨v₂, u₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · rintro ⟨u, v⟩ hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact ⟨(v, u), by simp [Gf, hp.1.1, hp.1.2, hp.2], rfl⟩
    have h := minDeg_left_of_max Gf S₂ S₁ hS₂ hS₁ (fun T₂ hT₂ => by
      rw [hflip T₂ S₁, hflip S₂ S₁, mul_comm (T₂.card : ℝ), mul_comm (S₂.card : ℝ)]
      exact hSmax (S₁, T₂) (by simp [P, P₁, P₂, hS₁, hT₂])) hy
    rw [hflip S₂ S₁, mul_comm (S₂.card : ℝ)] at h
    have heq : ρ / 2 * A = ρ * A / 2 := by ring
    rw [heq]
    exact h
  exact ⟨hρ0, hρ1, hu_ineq, hv_ineq, hdeg₁, hdeg₂⟩

/-! ### Finite probability helpers -/

private noncomputable def prob {α : Type*} [Fintype α] (μ : α → ℝ) (E : α → Prop) : ℝ :=
  open Classical in ∑ a : α, if E a then μ a else 0

private lemma prob_nonneg {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (E : α → Prop) : 0 ≤ prob μ E := by
  classical
  unfold prob
  exact Finset.sum_nonneg fun a _ => by split_ifs <;> [exact hμ a; exact le_rfl]

private lemma prob_mono {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    {E₁ E₂ : α → Prop} (h : ∀ a, E₁ a → E₂ a) : prob μ E₁ ≤ prob μ E₂ := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h a h1) h2
  · exact hμ a
  · exact le_rfl

private lemma prob_le_of_le_add {α : Type*} [Fintype α] {μ : α → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    {E E₁ E₂ : α → Prop} (h : ∀ a, E a → E₁ a ∨ E₂ a) :
    prob μ E ≤ prob μ E₁ + prob μ E₂ := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with ha h1 h2
  · linarith [hμ a]
  · linarith
  · linarith
  · rcases h a ha with h1' | h2' <;> contradiction
  · linarith [hμ a]
  · linarith [hμ a]
  · linarith [hμ a]
  · linarith

private lemma prob_iUnion_le {α ι : Type*} [Fintype α] [Fintype ι] {μ : α → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) {E : α → Prop} {F : ι → α → Prop}
    (h : ∀ a, 0 < μ a → E a → ∃ i, F i a) :
    prob μ E ≤ ∑ i : ι, prob μ (F i) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with ha
  · rcases eq_or_lt_of_le (hμ a) with h0 | hpos
    · rw [← h0]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> exact le_rfl
    · obtain ⟨i₀, hi₀⟩ := h a hpos ha
      calc
        μ a = if F i₀ a then μ a else 0 := by rw [ite_eq_left hi₀]
        _ ≤ ∑ i : ι, if F i a then μ a else 0 :=
            Finset.single_le_sum (f := fun i => if F i a then μ a else 0)
              (fun i _ => by split_ifs <;> [exact hμ a; exact le_rfl])
              (Finset.mem_univ i₀)
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hμ a; exact le_rfl]

private lemma sum_ite_inj_le {α β : Type*} [Fintype α] (g : α → β)
    (hg : Function.Injective g) (b : β) (μ : α → ℝ) (B : ℝ)
    (hB0 : 0 ≤ B) (hμ : ∀ a, μ a ≤ B) :
    open Classical in (∑ a : α, if b = g a then μ a else 0) ≤ B := by
  classical
  by_cases hex : ∃ a₀ : α, b = g a₀
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · rw [ite_eq_left ha₀]; exact hμ a₀
    · intro a _ hne
      rw [ite_eq_right]
      intro ha
      exact hne (hg (ha.symm.trans ha₀))
    · intro h; exact absurd (Finset.mem_univ a₀) h
  · push Not at hex
    rw [Finset.sum_eq_zero (fun a _ => ite_eq_right (hex a))]
    exact hB0

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
      have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a t)
      have ht0 : 0 ≤ ∏ i ∈ t, f i :=
        Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have ht1 : ∏ i ∈ t, f i ≤ 1 :=
        ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma isProbDist_prod {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (μ : ι → β → ℝ) (hμ : ∀ w, IsProbDist (μ w)) :
    IsProbDist (fun xv : ι → β => ∏ w : ι, μ w (xv w)) := by
  refine ⟨fun xv => Finset.prod_nonneg fun w _ => (hμ w).1 _, ?_⟩
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun w _ => (hμ w).2

private lemma prod_marginal_eq {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (μ : ι → β → ℝ) (hμ : ∀ w, IsProbDist (μ w)) (S : Finset ι) (t : S → β) :
    open Classical in
      ∑ xv : ι → β, (if ∀ v : S, xv v.1 = t v then ∏ w : ι, μ w (xv w) else 0) =
        ∏ v : S, μ v.1 (t v) := by
  classical
  let g : ι → β → ℝ := fun w b =>
    if hw : w ∈ S then (if b = t ⟨w, hw⟩ then μ w b else 0) else μ w b
  have hterm : ∀ xv : ι → β,
      (if ∀ v : S, xv v.1 = t v then ∏ w : ι, μ w (xv w) else 0) = ∏ w : ι, g w (xv w) := by
    intro xv
    split_ifs with h
    · refine Finset.prod_congr rfl fun w _ => ?_
      dsimp only [g]
      split_ifs with hw heq
      · rfl
      · exact absurd (h ⟨w, hw⟩) heq
      · rfl
    · push Not at h
      obtain ⟨v, hv⟩ := h
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ v.1) ?_
      simp [g, v.2, hv]
  simp_rw [hterm, ← Fintype.prod_sum]
  have hinner : ∀ w : ι, ∑ b : β, g w b = if hw : w ∈ S then μ w (t ⟨w, hw⟩) else 1 := by
    intro w
    dsimp only [g]
    split_ifs with hw
    · simp
    · exact (hμ w).2
  simp_rw [hinner]
  rw [← Finset.prod_subset (Finset.subset_univ S) (fun w _ hw => dite_eq_right hw),
    ← Finset.prod_coe_sort S]
  exact Finset.prod_congr rfl fun v _ => dite_eq_left v.2

private lemma prod_single_marginal {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (μ : ι → β → ℝ) (hμ : ∀ w, IsProbDist (μ w)) (w₀ : ι) (b₀ : β) :
    open Classical in
      ∑ xv : ι → β, (if xv w₀ = b₀ then ∏ w : ι, μ w (xv w) else 0) = μ w₀ b₀ := by
  classical
  have h := prod_marginal_eq μ hμ {w₀} (fun _ => b₀)
  rw [Finset.prod_coe_sort_eq_attach, Finset.prod_attach {w₀} (fun v => μ v b₀),
    Finset.prod_singleton] at h
  rw [← h]
  refine Finset.sum_congr rfl fun xv _ => ?_
  have hiff : xv w₀ = b₀ ↔ ∀ v : ({w₀} : Finset ι), xv v.1 = b₀ := by
    constructor
    · rintro rfl ⟨v, hv⟩; simp only [Finset.mem_singleton] at hv; dsimp only; rw [hv]
    · intro hv; exact hv ⟨w₀, Finset.mem_singleton_self _⟩
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

private lemma prod_pair_marginal {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (μ : ι → β → ℝ) (hμ : ∀ w, IsProbDist (μ w)) {w₁ w₂ : ι} (hne : w₁ ≠ w₂) (b₁ b₂ : β) :
    open Classical in
      ∑ xv : ι → β, (if xv w₁ = b₁ ∧ xv w₂ = b₂ then ∏ w : ι, μ w (xv w) else 0) =
        μ w₁ b₁ * μ w₂ b₂ := by
  classical
  let t : ({w₁, w₂} : Finset ι) → β := fun v => if v.1 = w₁ then b₁ else b₂
  have h := prod_marginal_eq μ hμ {w₁, w₂} t
  have hrhs : (∏ v : ({w₁, w₂} : Finset ι), μ v.1 (t v)) = μ w₁ b₁ * μ w₂ b₂ := by
    let S : Finset ι := {w₁, w₂}
    calc
      (∏ v : S, μ v.1 (t v))
          = ∏ v ∈ S.attach, (if v.1 = w₁ then μ w₁ b₁ else μ w₂ b₂) := by
            rw [Finset.prod_coe_sort_eq_attach]
            refine Finset.prod_congr rfl fun ⟨v, hv⟩ _ => ?_
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · simp [t]
            · simp [t, hne.symm]
      _ = ∏ v ∈ S, (if v = w₁ then μ w₁ b₁ else μ w₂ b₂) := by
            convert Finset.prod_attach S (fun v => if v = w₁ then μ w₁ b₁ else μ w₂ b₂)
      _ = μ w₁ b₁ * μ w₂ b₂ := by
            rw [Finset.prod_pair hne, ite_eq_left rfl, ite_eq_right hne.symm]
  rw [hrhs] at h
  rw [← h]
  refine Finset.sum_congr rfl fun xv _ => ?_
  have hiff : (xv w₁ = b₁ ∧ xv w₂ = b₂) ↔ ∀ v : ({w₁, w₂} : Finset ι), xv v.1 = t v := by
    constructor
    · rintro ⟨h1, h2⟩ ⟨v, hv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [t, hne.symm, h1, h2]
    · intro hv
      refine ⟨?_, ?_⟩
      · simpa [t] using hv ⟨w₁, by simp⟩
      · simpa [t, hne.symm] using hv ⟨w₂, by simp⟩
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

private def matchesTuple {ι α : Type*} (S : Finset ι) (xv : ι → Option α) (t : S → α) : Prop :=
  ∀ v : S, xv v.1 = some (t v)

private lemma matchesTuple_unique {ι α : Type*} {S : Finset ι} {xv : ι → Option α}
    {t₁ t₂ : S → α} (h₁ : matchesTuple S xv t₁) (h₂ : matchesTuple S xv t₂) : t₁ = t₂ :=
  funext fun v => Option.some.inj ((h₁ v).symm.trans (h₂ v))

private lemma prod_marginal_exists {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι]
    (μ : ι → Option α → ℝ) (hμ : ∀ w, IsProbDist (μ w)) (S : Finset ι) (Q : (S → α) → Prop) :
    open Classical in
      ∑ xv : ι → Option α,
        (if ∃ t : S → α, matchesTuple S xv t ∧ Q t then ∏ w : ι, μ w (xv w) else 0) =
      ∑ t : S → α, if Q t then ∏ v : S, μ v.1 (some (t v)) else 0 := by
  classical
  have hterm : ∀ xv : ι → Option α,
      (if ∃ t : S → α, matchesTuple S xv t ∧ Q t then ∏ w : ι, μ w (xv w) else 0) =
        ∑ t : S → α, if Q t then
          (if ∀ v : S, xv v.1 = some (t v) then ∏ w : ι, μ w (xv w) else 0) else 0 := by
    intro xv
    split_ifs with hex
    · obtain ⟨t₀, hm₀, hq₀⟩ := hex
      rw [Finset.sum_eq_single t₀]
      · simp only [hq₀, ↓reduceIte]
        have : ∀ v : S, xv v.1 = some (t₀ v) := hm₀
        simp [this]
      · intro t _ hne
        split_ifs with hqt hmt
        · exact absurd (matchesTuple_unique hmt hm₀) hne
        · rfl
        · rfl
      · intro h; exact absurd (Finset.mem_univ t₀) h
    · push Not at hex
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      split_ifs with hqt hmt
      · exact absurd hqt (hex t hmt)
      · rfl
      · rfl
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · convert prod_marginal_eq μ hμ S (fun v => some (t v))
  · simp

private noncomputable def condDist {α : Type*} [Fintype α]
    (π : α → ℝ) (S : α → Prop) (τ : ℝ) : Option α → ℝ :=
  open Classical in
    let m := ∑ x : α, if S x then π x else 0
    if τ ≤ m ∧ 0 < m then
      fun
        | some x => if S x then π x / m else 0
        | none => 0
    else
      fun
        | some _ => 0
        | none => 1

private lemma condDist_isProbDist {α : Type*} [Fintype α]
    (π : α → ℝ) (hπ : ∀ x, 0 ≤ π x) (S : α → Prop) (τ : ℝ) :
    IsProbDist (condDist π S τ) := by
  classical
  unfold condDist
  dsimp only
  split_ifs with hm
  · refine ⟨?_, ?_⟩
    · rintro (_ | x)
      · exact le_rfl
      · dsimp only
        split_ifs
        · exact div_nonneg (hπ x) hm.2.le
        · exact le_rfl
    · rw [Fintype.sum_option, zero_add]
      have : (∑ x : α, if S x then π x / ∑ y : α, if S y then π y else 0 else 0) =
          (∑ x : α, if S x then π x else 0) / ∑ y : α, if S y then π y else 0 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [this, div_self hm.2.ne']
  · refine ⟨?_, ?_⟩
    · rintro (_ | x) <;> norm_num
    · rw [Fintype.sum_option]
      simp

private lemma condDist_some_le {α : Type*} [Fintype α]
    (π : α → ℝ) (hπ : ∀ x, 0 ≤ π x) (S : α → Prop) {τ : ℝ} (hτ : 0 < τ) (x : α) :
    condDist π S τ (some x) ≤ τ⁻¹ * π x := by
  classical
  unfold condDist
  split_ifs with hm
  · dsimp only
    split_ifs
    · rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hτ hm.1) (hπ x)
    · exact mul_nonneg (inv_nonneg.mpr hτ.le) (hπ x)
  · dsimp only
    exact mul_nonneg (inv_nonneg.mpr hτ.le) (hπ x)

private lemma condDist_some_pos {α : Type*} [Fintype α]
    {π : α → ℝ} {S : α → Prop} {τ : ℝ} {x : α} (h : 0 < condDist π S τ (some x)) :
    S x ∧ 0 < π x := by
  classical
  unfold condDist at h
  split_ifs at h with hm
  · dsimp only at h
    split_ifs at h with hx
    · exact ⟨hx, (div_pos_iff_of_pos_right hm.2).mp h⟩
    · linarith
  · dsimp only at h
    linarith

private lemma condDist_none_pos {α : Type*} [Fintype α]
    {π : α → ℝ} {S : α → Prop} {τ : ℝ} (hτ : 0 < τ) (h : 0 < condDist π S τ none) :
    open Classical in (∑ x : α, if S x then π x else 0) < τ := by
  classical
  unfold condDist at h
  split_ifs at h with hm
  · linarith
  · by_contra hge
    push Not at hge
    exact hm ⟨hge, lt_of_lt_of_le hτ hge⟩

/-! ### Sections 2.2–2.3: Conditional resampling on a minimum-degree bipartite host -/

private def lsz {d : ℕ} (H : LayeredGraph d) (i : ℕ) : ℕ :=
  if h : i < d + 1 then H.sz ⟨i, h⟩ else 0

private abbrev LVert {d : ℕ} (H : LayeredGraph d) (i : ℕ) : Type :=
  Fin (lsz H i)

private def lparents {d : ℕ} (H : LayeredGraph d) (i : ℕ) (w : LVert H (i + 1)) :
    Finset (LVert H i) :=
  if h : i < d then
    let w' : Fin (H.sz (⟨i, h⟩ : Fin d).succ) :=
      ⟨w.val, by simpa [lsz, show i + 1 < d + 1 by omega] using w.isLt⟩
    (H.parents ⟨i, h⟩ w').map
      ⟨fun v => ⟨v.val, by simp [lsz, show i < d + 1 by omega]⟩,
        fun _ _ hv => Fin.ext (by simpa using congrArg (Fin.val (n := lsz H i)) hv)⟩
  else
    ∅

private lemma lparents_card_le {d : ℕ} {rb : Fin d → ℕ} {H : LayeredGraph d}
    (hH : H.HasParentBounds rb) {i : ℕ} (hi : i < d) (w : LVert H (i + 1)) :
    (lparents H i w).card ≤ rb ⟨i, hi⟩ := by
  simp only [lparents, hi, ↓reduceDIte, Finset.card_map]
  exact hH ⟨i, hi⟩ _

private structure Ctx where
  d : ℕ
  hd : 2 ≤ d
  rb : Fin d → ℕ
  hrb : ∀ i, 1 ≤ rb i
  H : LayeredGraph d
  hH : H.HasParentBounds rb
  A : ℕ
  B : ℕ
  hA : 1 ≤ A
  hB : 1 ≤ B
  adj : Fin A → Fin B → Prop
  q : ℝ
  hq : 0 < q
  hq1 : q ≤ 1
  hdeg₁ : open Classical in ∀ x : Fin A, q * (B : ℝ) ≤
    ((Finset.univ.filter fun y => adj x y).card : ℝ)
  hdeg₂ : open Classical in ∀ y : Fin B, q * (A : ℝ) ≤
    ((Finset.univ.filter fun x => adj x y).card : ℝ)

private def Ctx.partSz (c : Ctx) (i : ℕ) : ℕ :=
  if i % 2 = 0 then c.A else c.B

private lemma Ctx.partSz_pos (c : Ctx) (i : ℕ) : 0 < c.partSz i := by
  unfold Ctx.partSz
  split_ifs <;> [exact c.hA; exact c.hB]

private def Ctx.toHost (c : Ctx) (i : ℕ) (x : Fin (c.partSz i)) : Fin c.A ⊕ Fin c.B :=
  if h : i % 2 = 0 then
    Sum.inl ⟨x.val, by simpa [Ctx.partSz, h] using x.isLt⟩
  else
    Sum.inr ⟨x.val, by simpa [Ctx.partSz, h] using x.isLt⟩

private lemma Ctx.toHost_injective (c : Ctx) (i : ℕ) : Function.Injective (c.toHost i) := by
  intro x y hxy
  unfold Ctx.toHost at hxy
  split_ifs at hxy with h
  · exact Fin.ext (by simpa using hxy)
  · exact Fin.ext (by simpa using hxy)

private lemma Ctx.toHost_ne_succ (c : Ctx) (i : ℕ)
    (x : Fin (c.partSz (i + 1))) (y : Fin (c.partSz i)) :
    c.toHost (i + 1) x ≠ c.toHost i y := by
  unfold Ctx.toHost
  split_ifs with h1 h2 <;> simp <;> omega

private def Ctx.layerAdj (c : Ctx) (i : ℕ)
    (x : Fin (c.partSz i)) (y : Fin (c.partSz (i + 1))) : Prop :=
  (BipGraph.mk c.adj).toSimpleGraph.Adj (c.toHost i x) (c.toHost (i + 1) y)

private noncomputable def Ctx.layerDeg (c : Ctx) (i : ℕ) (x : Fin (c.partSz i)) : ℕ :=
  open Classical in (Finset.univ.filter fun y : Fin (c.partSz (i + 1)) => c.layerAdj i x y).card

private lemma Ctx.layerDeg_ge (c : Ctx) (i : ℕ) (x : Fin (c.partSz i)) :
    c.q * (c.partSz (i + 1) : ℝ) ≤ (c.layerDeg i x : ℝ) := by
  classical
  unfold Ctx.layerDeg
  by_cases hi : i % 2 = 0
  · have hi1 : (i + 1) % 2 ≠ 0 := by omega
    have hps : c.partSz (i + 1) = c.B := by simp [Ctx.partSz, hi1]
    conv_lhs => rw [hps]
    let x' : Fin c.A := ⟨x.val, by simpa [Ctx.partSz, hi] using x.isLt⟩
    have hcard :
        (Finset.univ.filter fun y : Fin (c.partSz (i + 1)) => c.layerAdj i x y).card =
          (Finset.univ.filter fun y : Fin c.B => c.adj x' y).card := by
      refine Finset.card_bij (fun y _ => ⟨y.val, hps ▸ y.isLt⟩) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ctx.layerAdj,
          Ctx.toHost, hi, hi1, ↓reduceDIte, BipGraph.toSimpleGraph] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ h
        exact Fin.ext (by simpa using h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.val, hps.symm ▸ y.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ctx.layerAdj,
          Ctx.toHost, hi, hi1, ↓reduceDIte, BipGraph.toSimpleGraph]
        exact hy
    rw [hcard]
    exact c.hdeg₁ x'
  · have hi1 : (i + 1) % 2 = 0 := by omega
    have hps : c.partSz (i + 1) = c.A := by simp [Ctx.partSz, hi1]
    conv_lhs => rw [hps]
    let x' : Fin c.B := ⟨x.val, by simpa [Ctx.partSz, hi] using x.isLt⟩
    have hcard :
        (Finset.univ.filter fun y : Fin (c.partSz (i + 1)) => c.layerAdj i x y).card =
          (Finset.univ.filter fun y : Fin c.A => c.adj y x').card := by
      refine Finset.card_bij (fun y _ => ⟨y.val, hps ▸ y.isLt⟩) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ctx.layerAdj,
          Ctx.toHost, hi, hi1, ↓reduceDIte, BipGraph.toSimpleGraph] at hy ⊢
        exact hy
      · intro y₁ _ y₂ _ h
        exact Fin.ext (by simpa using h)
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨⟨y.val, hps.symm ▸ y.isLt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ctx.layerAdj,
          Ctx.toHost, hi, hi1, ↓reduceDIte, BipGraph.toSimpleGraph]
        exact hy
    rw [hcard]
    exact c.hdeg₂ x'

private lemma Ctx.layerDeg_pos (c : Ctx) (i : ℕ) (x : Fin (c.partSz i)) :
    0 < (c.layerDeg i x : ℝ) :=
  lt_of_lt_of_le (mul_pos c.hq (by exact_mod_cast c.partSz_pos (i + 1))) (c.layerDeg_ge i x)

private lemma Ctx.inDeg0_ge (c : Ctx) (z : Fin (c.partSz 1)) :
    open Classical in
      c.q * (c.partSz 0 : ℝ) ≤
        ((Finset.univ.filter fun x : Fin (c.partSz 0) => c.layerAdj 0 x z).card : ℝ) := by
  classical
  have hp0 : c.partSz 0 = c.A := by simp [Ctx.partSz]
  have hp1 : c.partSz 1 = c.B := by simp [Ctx.partSz]
  conv_lhs => rw [hp0]
  let z' : Fin c.B := ⟨z.val, hp1 ▸ z.isLt⟩
  have hcard :
      (Finset.univ.filter fun x : Fin (c.partSz 0) => c.layerAdj 0 x z).card =
        (Finset.univ.filter fun x : Fin c.A => c.adj x z').card := by
    refine Finset.card_bij (fun x _ => ⟨x.val, hp0 ▸ x.isLt⟩) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ctx.layerAdj,
        Ctx.toHost, Nat.zero_mod, ↓reduceDIte, BipGraph.toSimpleGraph] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h; exact Fin.ext (congrArg Fin.val h)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨⟨x.val, hp0.symm ▸ x.isLt⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ctx.layerAdj,
        Ctx.toHost, Nat.zero_mod, ↓reduceDIte, BipGraph.toSimpleGraph]
      exact hx
  rw [hcard]
  exact c.hdeg₂ z'

private noncomputable def Ctx.unifNbr (c : Ctx) (i : ℕ)
    (x : Fin (c.partSz i)) (y : Fin (c.partSz (i + 1))) : ℝ :=
  open Classical in if c.layerAdj i x y then (c.layerDeg i x : ℝ)⁻¹ else 0

private lemma Ctx.unifNbr_isProbDist (c : Ctx) (i : ℕ) (x : Fin (c.partSz i)) :
    IsProbDist (c.unifNbr i x) := by
  classical
  have hdpos := c.layerDeg_pos i x
  refine ⟨fun y => by unfold Ctx.unifNbr; split_ifs <;> positivity, ?_⟩
  unfold Ctx.unifNbr
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hdpos.ne'

private lemma Ctx.unifNbr_le (c : Ctx) (i : ℕ)
    (x : Fin (c.partSz i)) (y : Fin (c.partSz (i + 1))) :
    open Classical in
      c.unifNbr i x y ≤ if c.layerAdj i x y then (c.q * (c.partSz (i + 1) : ℝ))⁻¹ else 0 := by
  classical
  unfold Ctx.unifNbr
  split_ifs
  · exact inv_anti₀ (mul_pos c.hq (by exact_mod_cast c.partSz_pos (i + 1))) (c.layerDeg_ge i x)
  · exact le_rfl

private def Ctx.hCard (c : Ctx) : ℕ := Fintype.card c.H.PlusVert

private def Ctx.maxRb (c : Ctx) : ℕ := Finset.univ.sup c.rb

private noncomputable def Ctx.eta (c : Ctx) : ℝ := (9 * ((c.hCard : ℝ) + 1))⁻¹

private lemma Ctx.eta_pos (c : Ctx) : 0 < c.eta := by
  unfold Ctx.eta; positivity

private lemma Ctx.eta_le_one (c : Ctx) : c.eta ≤ 1 := by
  unfold Ctx.eta
  rw [inv_le_one₀ (by positivity)]
  have : (0 : ℝ) ≤ (c.hCard : ℝ) := Nat.cast_nonneg _
  linarith

private abbrev Ctx.Step (c : Ctx) (i : ℕ) : Type :=
  Fin (c.partSz (i + 1)) × (LVert c.H i → Option (Fin (c.partSz i)))

private abbrev Ctx.Hist (c : Ctx) : ℕ → Type
  | 0 => PUnit
  | i + 1 => c.Hist i × c.Step i

private instance Ctx.instFintypeHist (c : Ctx) : ∀ i, Fintype (c.Hist i)
  | 0 => inferInstanceAs (Fintype PUnit)
  | i + 1 => @instFintypeProd _ _ (c.instFintypeHist i) inferInstance

private def Ctx.truncHist (c : Ctx) : {j i : ℕ} → i ≤ j → c.Hist j → c.Hist i
  | 0, i, h, f => cast (congrArg c.Hist (show 0 = i by omega)) f
  | j + 1, i, h, (f, s) =>
      if hij : i = j + 1 then cast (congrArg c.Hist hij.symm) (f, s)
      else c.truncHist (by omega) f

private lemma Ctx.truncHist_refl (c : Ctx) : ∀ (i : ℕ) (f : c.Hist i),
    c.truncHist (le_refl i) f = f
  | 0, _ => rfl
  | i + 1, (f, s) => by dsimp only [Ctx.truncHist]; rw [dite_eq_left rfl]; rfl

private lemma Ctx.truncHist_succ (c : Ctx) {i j : ℕ} (h : i ≤ j)
    (f : c.Hist j) (s : c.Step j) :
    c.truncHist (Nat.le_succ_of_le h) (f, s) = c.truncHist h f := by
  have hne : i ≠ j + 1 := by omega
  simp [Ctx.truncHist, hne]

private lemma Ctx.truncHist_trans (c : Ctx) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    ∀ f : c.Hist k, c.truncHist hij (c.truncHist hjk f) = c.truncHist (hij.trans hjk) f := by
  induction k with
  | zero =>
      obtain rfl : j = 0 := by omega
      obtain rfl : i = 0 := by omega
      intro f; rfl
  | succ k ih =>
      rintro ⟨f, s⟩
      by_cases hje : j = k + 1
      · subst hje
        rw [c.truncHist_refl]
      · have hjk' : j ≤ k := by omega
        rw [c.truncHist_succ hjk', c.truncHist_succ (hij.trans hjk'), ih hjk']

private def Ctx.getStep (c : Ctx) {m k : ℕ} (h : k < m) (f : c.Hist m) : c.Step k :=
  (c.truncHist h f).2

private abbrev Ctx.getAnchor (c : Ctx) {m k : ℕ} (h : k < m) (f : c.Hist m) :
    Fin (c.partSz (k + 1)) :=
  (c.getStep h f).1

private abbrev Ctx.getVec (c : Ctx) {m k : ℕ} (h : k < m) (f : c.Hist m) :
    LVert c.H k → Option (Fin (c.partSz k)) :=
  (c.getStep h f).2

private lemma Ctx.getStep_last (c : Ctx) (k : ℕ) (f : c.Hist k) (s : c.Step k) :
    c.getStep (Nat.lt_succ_self k) (f, s) = s := by
  unfold Ctx.getStep
  rw [c.truncHist_refl]

private lemma Ctx.getStep_of_lt (c : Ctx) {m k : ℕ} (h : k < m) (f : c.Hist m) (s : c.Step m) :
    c.getStep (Nat.lt_succ_of_lt h) (f, s) = c.getStep h f := by
  unfold Ctx.getStep
  rw [c.truncHist_succ h]

private lemma Ctx.getStep_trunc (c : Ctx) {i j k : ℕ} (hki : k < i) (hij : i ≤ j)
    (f : c.Hist j) :
    c.getStep hki (c.truncHist hij f) = c.getStep (lt_of_lt_of_le hki hij) f := by
  unfold Ctx.getStep
  rw [c.truncHist_trans]

private noncomputable def Ctx.anchorLaw (c : Ctx) :
    (i : ℕ) → c.Hist i → Fin (c.partSz (i + 1)) → ℝ
  | 0, _ => fun _ => (c.partSz 1 : ℝ)⁻¹
  | i + 1, (_, (z, _)) => c.unifNbr (i + 1) z

private lemma Ctx.anchorLaw_isProbDist (c : Ctx) :
    ∀ (i : ℕ) (f : c.Hist i), IsProbDist (c.anchorLaw i f)
  | 0, _ => by
      have hp : (0 : ℝ) < (c.partSz 1 : ℝ) := by exact_mod_cast c.partSz_pos 1
      refine ⟨fun _ => inv_nonneg.mpr hp.le, ?_⟩
      simp only [Ctx.anchorLaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_inv_cancel₀ hp.ne'
  | i + 1, (_, (z, _)) => c.unifNbr_isProbDist (i + 1) z

private lemma Ctx.anchorLaw_le (c : Ctx) :
    ∀ (i : ℕ) (f : c.Hist i) (z : Fin (c.partSz (i + 1))),
      c.anchorLaw i f z ≤
        1 / ((c.partSz (i + 1) : ℝ) * c.q ^ (if 2 ≤ i + 1 then 1 else 0))
  | 0, _, _ => by simp [Ctx.anchorLaw]
  | i + 1, (_, (z₀, _)), z => by
      classical
      have h1 : (if 2 ≤ i + 1 + 1 then 1 else 0) = 1 := by simp
      rw [h1, pow_one, Ctx.anchorLaw]
      calc
        c.unifNbr (i + 1) z₀ z
            ≤ if c.layerAdj (i + 1) z₀ z then (c.q * (c.partSz (i + 2) : ℝ))⁻¹ else 0 :=
              c.unifNbr_le (i + 1) z₀ z
        _ ≤ (c.q * (c.partSz (i + 2) : ℝ))⁻¹ := by
              split_ifs
              · exact le_rfl
              · exact inv_nonneg.mpr (mul_nonneg c.hq.le (Nat.cast_nonneg _))
        _ = 1 / ((c.partSz (i + 2) : ℝ) * c.q) := by rw [one_div, mul_comm]

private noncomputable def Ctx.mkXLaw (c : Ctx) (i : ℕ)
    (π : Fin (c.partSz i) → ℝ) (z : Fin (c.partSz (i + 1))) :
    Option (Fin (c.partSz i)) → ℝ :=
  if i < c.d then
    condDist π (fun x => c.layerAdj i x z) (c.eta * c.q)
  else
    condDist π (fun _ => True) 1

private noncomputable def Ctx.refLaw (c : Ctx) :
    (i : ℕ) → c.Hist i → LVert c.H i → Fin (c.partSz i) → ℝ
  | 0, _, _ => fun _ => (c.partSz 0 : ℝ)⁻¹
  | k + 1, (f_k, (_, x_k)), w =>
      open Classical in
      if h : ∃ t : lparents c.H k w → Fin (c.partSz k), matchesTuple (lparents c.H k w) x_k t then
        let t := Classical.choose h
        let pProd := fun z : Fin (c.partSz (k + 1)) =>
          ∏ v : lparents c.H k w, c.mkXLaw k (c.refLaw k f_k v.1) z (some (t v))
        let pProb := ∑ z : Fin (c.partSz (k + 1)), c.anchorLaw k f_k z * pProd z
        let pRef := ∏ v : lparents c.H k w, c.refLaw k f_k v.1 (t v)
        if 0 < pProb ∧ c.eta * pRef ≤ pProb then
          fun x => c.anchorLaw k f_k x * pProd x / pProb
        else
          fun _ => 0
      else
        fun _ => 0

private noncomputable def Ctx.xLaw (c : Ctx) (i : ℕ) (f : c.Hist i)
    (z : Fin (c.partSz (i + 1))) (w : LVert c.H i) : Option (Fin (c.partSz i)) → ℝ :=
  c.mkXLaw i (c.refLaw i f w) z

private noncomputable def Ctx.vecLaw (c : Ctx) (i : ℕ) (f : c.Hist i)
    (z : Fin (c.partSz (i + 1))) (xv : LVert c.H i → Option (Fin (c.partSz i))) : ℝ :=
  ∏ w : LVert c.H i, c.xLaw i f z w (xv w)

private noncomputable def Ctx.parentProd (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) (z : Fin (c.partSz (k + 1)))
    (t : lparents c.H k w → Fin (c.partSz k)) : ℝ :=
  ∏ v : lparents c.H k w, c.xLaw k f_k z v.1 (some (t v))

private noncomputable def Ctx.parentProb (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) (t : lparents c.H k w → Fin (c.partSz k)) : ℝ :=
  ∑ z : Fin (c.partSz (k + 1)), c.anchorLaw k f_k z * c.parentProd k f_k w z t

private noncomputable def Ctx.parentRefProb (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) (t : lparents c.H k w → Fin (c.partSz k)) : ℝ :=
  ∏ v : lparents c.H k w, c.refLaw k f_k v.1 (t v)

private def Ctx.IsValidTuple (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) (t : lparents c.H k w → Fin (c.partSz k)) : Prop :=
  0 < c.parentProb k f_k w t ∧ c.eta * c.parentRefProb k f_k w t ≤ c.parentProb k f_k w t

private noncomputable def Ctx.nextRef (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) (t : lparents c.H k w → Fin (c.partSz k)) :
    Fin (c.partSz (k + 1)) → ℝ :=
  open Classical in
  if c.IsValidTuple k f_k w t then
    fun x => c.anchorLaw k f_k x * c.parentProd k f_k w x t / c.parentProb k f_k w t
  else
    fun _ => 0

private lemma Ctx.refLaw_succ_eq_of_matches (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (z_k : Fin (c.partSz (k + 1))) (x_k : LVert c.H k → Option (Fin (c.partSz k)))
    (w : LVert c.H (k + 1)) {t : lparents c.H k w → Fin (c.partSz k)}
    (ht : matchesTuple (lparents c.H k w) x_k t) :
    c.refLaw (k + 1) (f_k, (z_k, x_k)) w = c.nextRef k f_k w t := by
  classical
  have hex : ∃ t', matchesTuple (lparents c.H k w) x_k t' := ⟨t, ht⟩
  have hch : Classical.choose hex = t := matchesTuple_unique (Classical.choose_spec hex) ht
  funext x
  unfold Ctx.nextRef
  by_cases hv : c.IsValidTuple k f_k w t
  · rw [ite_eq_left hv]
    simp only [Ctx.refLaw, hex, ↓reduceDIte, hch]
    split_ifs with h1
    · rfl
    · exact absurd hv h1
  · rw [ite_eq_right hv]
    simp only [Ctx.refLaw, hex, ↓reduceDIte, hch]
    split_ifs with h1
    · exact absurd h1 hv
    · rfl

private lemma Ctx.refLaw_succ_pos (c : Ctx) {k : ℕ} {f_k : c.Hist k}
    {z_k : Fin (c.partSz (k + 1))} {x_k : LVert c.H k → Option (Fin (c.partSz k))}
    {w : LVert c.H (k + 1)} {x : Fin (c.partSz (k + 1))}
    (h : 0 < c.refLaw (k + 1) (f_k, (z_k, x_k)) w x) :
    ∃ t : lparents c.H k w → Fin (c.partSz k),
      matchesTuple (lparents c.H k w) x_k t ∧ c.IsValidTuple k f_k w t ∧
      c.refLaw (k + 1) (f_k, (z_k, x_k)) w = c.nextRef k f_k w t := by
  classical
  by_cases hex : ∃ t, matchesTuple (lparents c.H k w) x_k t
  · obtain ⟨t, ht⟩ := hex
    rw [c.refLaw_succ_eq_of_matches k f_k z_k x_k w ht] at h
    unfold Ctx.nextRef at h
    split_ifs at h with hv
    · exact ⟨t, ht, hv, c.refLaw_succ_eq_of_matches k f_k z_k x_k w ht⟩
    · linarith
  · simp [Ctx.refLaw, hex] at h

private lemma Ctx.mkXLaw_isProbDist (c : Ctx) (i : ℕ) {π : Fin (c.partSz i) → ℝ}
    (hπ : ∀ x, 0 ≤ π x) (z : Fin (c.partSz (i + 1))) :
    IsProbDist (c.mkXLaw i π z) := by
  unfold Ctx.mkXLaw
  split_ifs
  · exact condDist_isProbDist π hπ _ _
  · exact condDist_isProbDist π hπ _ _

private lemma Ctx.refLaw_nonneg_and_sum (c : Ctx) :
    ∀ (i : ℕ) (f : c.Hist i) (w : LVert c.H i),
      (∀ x, 0 ≤ c.refLaw i f w x) ∧ ∑ x : Fin (c.partSz i), c.refLaw i f w x ≤ 1
  | 0, _, _ => by
      have hp : (0 : ℝ) < (c.partSz 0 : ℝ) := by exact_mod_cast c.partSz_pos 0
      refine ⟨fun _ => inv_nonneg.mpr hp.le, ?_⟩
      simp only [Ctx.refLaw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hp.ne', le_rfl]
  | k + 1, (f_k, (z_k, x_k)), w => by
      classical
      have ih := c.refLaw_nonneg_and_sum k f_k
      by_cases hex : ∃ t, matchesTuple (lparents c.H k w) x_k t
      · obtain ⟨t, ht⟩ := hex
        rw [c.refLaw_succ_eq_of_matches k f_k z_k x_k w ht]
        unfold Ctx.nextRef
        split_ifs with hv
        · refine ⟨fun x => div_nonneg (mul_nonneg ((c.anchorLaw_isProbDist k f_k).1 x)
            (Finset.prod_nonneg fun v _ => (c.mkXLaw_isProbDist k (ih v.1).1 x).1 _)) hv.1.le, ?_⟩
          rw [← Finset.sum_div]
          exact (div_self hv.1.ne').le
        · exact ⟨fun _ => le_rfl, by simp⟩
      · have h0 : ∀ x, c.refLaw (k + 1) (f_k, (z_k, x_k)) w x = 0 := fun x => by
          simp [Ctx.refLaw, hex]
        simp [h0]

private lemma Ctx.xLaw_isProbDist (c : Ctx) (i : ℕ) (f : c.Hist i)
    (z : Fin (c.partSz (i + 1))) (w : LVert c.H i) :
    IsProbDist (c.xLaw i f z w) :=
  c.mkXLaw_isProbDist i (c.refLaw_nonneg_and_sum i f w).1 z

private lemma Ctx.vecLaw_isProbDist (c : Ctx) (i : ℕ) (f : c.Hist i)
    (z : Fin (c.partSz (i + 1))) :
    IsProbDist (c.vecLaw i f z) :=
  isProbDist_prod _ (c.xLaw_isProbDist i f z)

private lemma Ctx.parentProd_nonneg (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) (z : Fin (c.partSz (k + 1)))
    (t : lparents c.H k w → Fin (c.partSz k)) :
    0 ≤ c.parentProd k f_k w z t :=
  Finset.prod_nonneg fun v _ => (c.xLaw_isProbDist k f_k z v.1).1 _

private lemma Ctx.parentProb_nonneg (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) (t : lparents c.H k w → Fin (c.partSz k)) :
    0 ≤ c.parentProb k f_k w t :=
  Finset.sum_nonneg fun z _ => mul_nonneg ((c.anchorLaw_isProbDist k f_k).1 z)
    (c.parentProd_nonneg k f_k w z t)

private lemma Ctx.parentRefProb_nonneg (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) (t : lparents c.H k w → Fin (c.partSz k)) :
    0 ≤ c.parentRefProb k f_k w t :=
  Finset.prod_nonneg fun v _ => (c.refLaw_nonneg_and_sum k f_k v.1).1 _

private lemma Ctx.nextRef_nonneg (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) (t : lparents c.H k w → Fin (c.partSz k))
    (x : Fin (c.partSz (k + 1))) :
    0 ≤ c.nextRef k f_k w t x := by
  classical
  unfold Ctx.nextRef
  split_ifs with hv
  · exact div_nonneg (mul_nonneg ((c.anchorLaw_isProbDist k f_k).1 x)
      (c.parentProd_nonneg k f_k w x t)) hv.1.le
  · exact le_rfl

private lemma Ctx.nextRef_sum_eq_one (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) {t : lparents c.H k w → Fin (c.partSz k)}
    (hv : c.IsValidTuple k f_k w t) :
    ∑ x : Fin (c.partSz (k + 1)), c.nextRef k f_k w t x = 1 := by
  classical
  unfold Ctx.nextRef
  rw [ite_eq_left hv, ← Finset.sum_div]
  exact div_self hv.1.ne'

private noncomputable def Ctx.histProb (c : Ctx) : (i : ℕ) → c.Hist i → ℝ
  | 0, _ => 1
  | i + 1, (f, (z, xv)) => c.histProb i f * c.anchorLaw i f z * c.vecLaw i f z xv

private lemma Ctx.sum_hist_succ (c : Ctx) (i : ℕ) (g : c.Hist (i + 1) → ℝ) :
    ∑ f : c.Hist (i + 1), g f =
      ∑ f : c.Hist i, ∑ z : Fin (c.partSz (i + 1)),
        ∑ xv : LVert c.H i → Option (Fin (c.partSz i)), g (f, (z, xv)) := by
  change ∑ p : c.Hist i × (Fin (c.partSz (i + 1)) × (LVert c.H i → Option (Fin (c.partSz i)))),
    g p = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Fintype.sum_prod_type]

private lemma Ctx.sum_histProb_succ_mul (c : Ctx) (i : ℕ) (g : c.Hist (i + 1) → ℝ) :
    ∑ f : c.Hist (i + 1), c.histProb (i + 1) f * g f =
      ∑ f : c.Hist i, c.histProb i f *
        ∑ z : Fin (c.partSz (i + 1)), c.anchorLaw i f z *
          ∑ xv : LVert c.H i → Option (Fin (c.partSz i)),
            c.vecLaw i f z xv * g (f, (z, xv)) := by
  rw [c.sum_hist_succ]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [Ctx.histProb, mul_assoc, ← Finset.mul_sum]

private lemma Ctx.histProb_isProbDist (c : Ctx) : ∀ i : ℕ, IsProbDist (c.histProb i)
  | 0 => ⟨fun _ => zero_le_one, by simp [Ctx.histProb, Ctx.Hist]⟩
  | i + 1 => by
      have ih := c.histProb_isProbDist i
      refine ⟨fun (f, (z, xv)) =>
        mul_nonneg (mul_nonneg (ih.1 f) ((c.anchorLaw_isProbDist i f).1 z))
          ((c.vecLaw_isProbDist i f z).1 xv), ?_⟩
      have h := c.sum_histProb_succ_mul i (fun _ => 1)
      simp only [mul_one, (c.vecLaw_isProbDist i _ _).2, (c.anchorLaw_isProbDist i _).2] at h
      rw [h, ih.2]

private lemma Ctx.histProb_trunc_pos (c : Ctx) {i j : ℕ} (h : i ≤ j) :
    ∀ {f : c.Hist j}, 0 < c.histProb j f → 0 < c.histProb i (c.truncHist h f) := by
  induction j with
  | zero =>
      obtain rfl : i = 0 := by omega
      intro _ _; simp [Ctx.histProb]
  | succ j ih =>
      rintro ⟨f, ⟨z, xv⟩⟩ hpos
      by_cases hij : i = j + 1
      · subst hij; rwa [c.truncHist_refl]
      · have h' : i ≤ j := by omega
        rw [c.truncHist_succ h']
        refine ih h' ?_
        rcases eq_or_lt_of_le ((c.histProb_isProbDist j).1 f) with h0 | hp
        · simp [Ctx.histProb, ← h0] at hpos
        · exact hp

private lemma Ctx.sum_hist_trunc (c : Ctx) {i j : ℕ} (h : i ≤ j) (g : c.Hist i → ℝ) :
    ∑ f : c.Hist j, c.histProb j f * g (c.truncHist h f) =
      ∑ f : c.Hist i, c.histProb i f * g f := by
  induction j with
  | zero =>
      obtain rfl : i = 0 := by omega
      rfl
  | succ j ih =>
      by_cases hij : i = j + 1
      · subst hij
        simp_rw [c.truncHist_refl]
      · have h' : i ≤ j := by omega
        rw [c.sum_histProb_succ_mul]
        simp_rw [c.truncHist_succ h', ← Finset.sum_mul, (c.vecLaw_isProbDist j _ _).2,
          one_mul, ← Finset.sum_mul, (c.anchorLaw_isProbDist j _).2, one_mul]
        exact ih h'

private lemma Ctx.prob_trunc (c : Ctx) {i j : ℕ} (h : i ≤ j) (E : c.Hist i → Prop) :
    prob (c.histProb j) (fun f => E (c.truncHist h f)) = prob (c.histProb i) E := by
  classical
  have h1 := c.sum_hist_trunc h (fun f => if E f then (1 : ℝ) else 0)
  unfold prob
  convert h1 using 2 <;> simp [mul_ite]

private lemma Ctx.prob_succ_le_of_step (c : Ctx) (i : ℕ) (E : c.Hist (i + 1) → Prop) (M : ℝ)
    (hM : ∀ (f : c.Hist i) (z : Fin (c.partSz (i + 1))),
      prob (c.vecLaw i f z) (fun xv => E (f, (z, xv))) ≤ M) :
    prob (c.histProb (i + 1)) E ≤ M := by
  classical
  have h1 := c.sum_histProb_succ_mul i (fun f => if E f then (1 : ℝ) else 0)
  have h2 : prob (c.histProb (i + 1)) E =
      ∑ f : c.Hist i, c.histProb i f *
        ∑ z : Fin (c.partSz (i + 1)), c.anchorLaw i f z *
          prob (c.vecLaw i f z) (fun xv => E (f, (z, xv))) := by
    unfold prob
    convert h1 using 1
    · refine Finset.sum_congr rfl fun _ _ => by simp [mul_ite]
    · refine Finset.sum_congr rfl fun _ _ => congrArg _ <|
        Finset.sum_congr rfl fun _ _ => congrArg _ <|
          Finset.sum_congr rfl fun _ _ => by simp [mul_ite]
  rw [h2]
  calc
    _ ≤ ∑ f : c.Hist i, c.histProb i f *
          ∑ z : Fin (c.partSz (i + 1)), c.anchorLaw i f z * M :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hM f z)
            ((c.anchorLaw_isProbDist i f).1 z))
          ((c.histProb_isProbDist i).1 f)
    _ = M := by
        simp_rw [← Finset.sum_mul, (c.anchorLaw_isProbDist i _).2, one_mul,
          ← Finset.sum_mul, (c.histProb_isProbDist i).2, one_mul]

private lemma Ctx.prob_succ_le_of_anchor (c : Ctx) (i : ℕ)
    (E : c.Hist i → Fin (c.partSz (i + 1)) → Prop) (M : ℝ)
    (hM : ∀ f : c.Hist i, prob (c.anchorLaw i f) (E f) ≤ M) :
    prob (c.histProb (i + 1)) (fun p => E p.1 p.2.1) ≤ M := by
  classical
  have h1 := c.sum_histProb_succ_mul i (fun p => if E p.1 p.2.1 then (1 : ℝ) else 0)
  have h2 : prob (c.histProb (i + 1)) (fun p => E p.1 p.2.1) =
      ∑ f : c.Hist i, c.histProb i f * prob (c.anchorLaw i f) (E f) := by
    unfold prob
    rw [show (∑ a : c.Hist (i + 1), if E a.1 a.2.1 then c.histProb (i + 1) a else 0) =
        ∑ a : c.Hist (i + 1), c.histProb (i + 1) a * if E a.1 a.2.1 then 1 else 0 from
        Finset.sum_congr rfl fun _ _ => by simp [mul_ite], h1]
    refine Finset.sum_congr rfl fun f _ => congrArg _ ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases he : E f z
    · simp only [he, ↓reduceIte, mul_one, (c.vecLaw_isProbDist i f z).2]
    · simp only [he, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [h2]
  calc
    _ ≤ ∑ f : c.Hist i, c.histProb i f * M :=
        Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hM f)
          ((c.histProb_isProbDist i).1 f)
    _ = M := by rw [← Finset.sum_mul, (c.histProb_isProbDist i).2, one_mul]

/-! #### Likelihood-failure and low-mass-failure bounds -/

private def Ctx.BadTuple (c : Ctx) (k : ℕ) (w : LVert c.H (k + 1)) (f : c.Hist (k + 1)) : Prop :=
  ∃ t : lparents c.H k w → Fin (c.partSz k),
    matchesTuple (lparents c.H k w) f.2.2 t ∧ ¬ c.IsValidTuple k f.1 w t

private lemma Ctx.prob_badTuple_le (c : Ctx) (k : ℕ) (w : LVert c.H (k + 1)) :
    prob (c.histProb (k + 1)) (c.BadTuple k w) ≤ c.eta := by
  classical
  have h1 := c.sum_histProb_succ_mul k (fun f => if c.BadTuple k w f then (1 : ℝ) else 0)
  have hrewrite : prob (c.histProb (k + 1)) (c.BadTuple k w) =
      ∑ f_k : c.Hist k, c.histProb k f_k *
        ∑ z_k : Fin (c.partSz (k + 1)), c.anchorLaw k f_k z_k *
          ∑ t : lparents c.H k w → Fin (c.partSz k),
            if ¬ c.IsValidTuple k f_k w t then c.parentProd k f_k w z_k t else 0 := by
    unfold prob
    rw [show (∑ a : c.Hist (k + 1), if c.BadTuple k w a then c.histProb (k + 1) a else 0) =
        ∑ a : c.Hist (k + 1), c.histProb (k + 1) a * if c.BadTuple k w a then 1 else 0 from
        Finset.sum_congr rfl fun _ _ => by simp [mul_ite], h1]
    refine Finset.sum_congr rfl fun f_k _ => congrArg _ <|
      Finset.sum_congr rfl fun z_k _ => congrArg _ ?_
    have hm := prod_marginal_exists (c.xLaw k f_k z_k) (c.xLaw_isProbDist k f_k z_k)
      (lparents c.H k w) (fun t => ¬ c.IsValidTuple k f_k w t)
    convert hm using 1
    · refine Finset.sum_congr rfl fun xv _ => ?_
      unfold Ctx.BadTuple Ctx.vecLaw
      dsimp only
      split_ifs <;> simp
    · refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> rfl
  rw [hrewrite]
  have hstep : ∀ f_k : c.Hist k,
      ∑ z_k : Fin (c.partSz (k + 1)), c.anchorLaw k f_k z_k *
        ∑ t : lparents c.H k w → Fin (c.partSz k),
          (if ¬ c.IsValidTuple k f_k w t then c.parentProd k f_k w z_k t else 0) ≤ c.eta := by
    intro f_k
    have hswap :
        ∑ z_k : Fin (c.partSz (k + 1)), c.anchorLaw k f_k z_k *
          ∑ t : lparents c.H k w → Fin (c.partSz k),
            (if ¬ c.IsValidTuple k f_k w t then c.parentProd k f_k w z_k t else 0) =
        ∑ t : lparents c.H k w → Fin (c.partSz k),
          if ¬ c.IsValidTuple k f_k w t then c.parentProb k f_k w t else 0 := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp [Ctx.parentProb]
    rw [hswap]
    have hbad : ∀ t : lparents c.H k w → Fin (c.partSz k),
        ¬ c.IsValidTuple k f_k w t → c.parentProb k f_k w t ≤ c.eta * c.parentRefProb k f_k w t := by
      intro t hnv
      unfold Ctx.IsValidTuple at hnv
      rcases eq_or_lt_of_le (c.parentProb_nonneg k f_k w t) with h0 | hpos
      · rw [← h0]; exact mul_nonneg c.eta_pos.le (c.parentRefProb_nonneg k f_k w t)
      · by_contra hgt; push Not at hgt; exact hnv ⟨hpos, hgt.le⟩
    calc
      ∑ t : lparents c.H k w → Fin (c.partSz k),
          (if ¬ c.IsValidTuple k f_k w t then c.parentProb k f_k w t else 0)
          ≤ ∑ t : lparents c.H k w → Fin (c.partSz k), c.eta * c.parentRefProb k f_k w t := by
            refine Finset.sum_le_sum fun t _ => ?_
            split_ifs with hv
            · exact mul_nonneg c.eta_pos.le (c.parentRefProb_nonneg k f_k w t)
            · exact hbad t hv
      _ = c.eta * ∑ t : lparents c.H k w → Fin (c.partSz k),
            ∏ v : lparents c.H k w, c.refLaw k f_k v.1 (t v) := by
            rw [← Finset.mul_sum]; rfl
      _ = c.eta * ∏ v : lparents c.H k w, ∑ x : Fin (c.partSz k), c.refLaw k f_k v.1 x := by
            rw [Fintype.prod_sum]
      _ ≤ c.eta * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ c.eta_pos.le
            exact prod_le_one_of_nonneg Finset.univ
              (fun v : lparents c.H k w => ∑ x : Fin (c.partSz k), c.refLaw k f_k v.1 x)
              (fun v _ => Finset.sum_nonneg fun x _ => (c.refLaw_nonneg_and_sum k f_k v.1).1 x)
              (fun v _ => (c.refLaw_nonneg_and_sum k f_k v.1).2)
      _ = c.eta := mul_one _
  calc
    _ ≤ ∑ f_k : c.Hist k, c.histProb k f_k * c.eta :=
        Finset.sum_le_sum fun f_k _ => mul_le_mul_of_nonneg_left (hstep f_k)
          ((c.histProb_isProbDist k).1 f_k)
    _ = c.eta := by rw [← Finset.sum_mul, (c.histProb_isProbDist k).2, one_mul]

private def Ctx.LowMass (c : Ctx) (k : ℕ) (f_k : c.Hist k) (w : LVert c.H (k + 1))
    (t : lparents c.H k w → Fin (c.partSz k)) (z : Fin (c.partSz (k + 2))) : Prop :=
  open Classical in
    (∑ x : Fin (c.partSz (k + 1)),
      if c.layerAdj (k + 1) x z then c.nextRef k f_k w t x else 0) < c.eta * c.q

private def Ctx.BadMass (c : Ctx) (k : ℕ) (w : LVert c.H (k + 1)) (f : c.Hist (k + 2)) : Prop :=
  ∃ t : lparents c.H k w → Fin (c.partSz k),
    matchesTuple (lparents c.H k w) f.1.2.2 t ∧
    c.IsValidTuple k f.1.1 w t ∧
    c.LowMass k f.1.1 w t f.2.1

private lemma Ctx.sum_parentProb_le_one (c : Ctx) (k : ℕ) (f_k : c.Hist k)
    (w : LVert c.H (k + 1)) :
    ∑ t : lparents c.H k w → Fin (c.partSz k), c.parentProb k f_k w t ≤ 1 := by
  unfold Ctx.parentProb
  rw [Finset.sum_comm]
  calc
    ∑ z : Fin (c.partSz (k + 1)),
        ∑ t : lparents c.H k w → Fin (c.partSz k),
          c.anchorLaw k f_k z * c.parentProd k f_k w z t
        = ∑ z : Fin (c.partSz (k + 1)), c.anchorLaw k f_k z *
            ∏ v : lparents c.H k w, ∑ x : Fin (c.partSz k), c.xLaw k f_k z v.1 (some x) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.mul_sum, Fintype.prod_sum]
          rfl
    _ ≤ ∑ z : Fin (c.partSz (k + 1)), c.anchorLaw k f_k z * 1 := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
            ((c.anchorLaw_isProbDist k f_k).1 z)
          refine prod_le_one_of_nonneg Finset.univ
            (fun v : lparents c.H k w => ∑ x : Fin (c.partSz k), c.xLaw k f_k z v.1 (some x))
            (fun v _ => Finset.sum_nonneg fun x _ => (c.xLaw_isProbDist k f_k z v.1).1 _)
            (fun v _ => ?_)
          have hsum := (c.xLaw_isProbDist k f_k z v.1).2
          rw [Fintype.sum_option] at hsum
          linarith [(c.xLaw_isProbDist k f_k z v.1).1 none]
    _ = 1 := by simp [(c.anchorLaw_isProbDist k f_k).2]

private lemma Ctx.prob_badMass_le (c : Ctx) (k : ℕ) (w : LVert c.H (k + 1)) :
    prob (c.histProb (k + 2)) (c.BadMass k w) ≤ c.eta := by
  classical
  let E' : c.Hist (k + 1) → Fin (c.partSz (k + 2)) → Prop := fun f z =>
    ∃ t : lparents c.H k w → Fin (c.partSz k),
      matchesTuple (lparents c.H k w) f.2.2 t ∧
      c.IsValidTuple k f.1 w t ∧
      c.LowMass k f.1 w t z
  have hdrop : prob (c.histProb (k + 2)) (c.BadMass k w) =
      ∑ f : c.Hist (k + 1), c.histProb (k + 1) f *
        ∑ z : Fin (c.partSz (k + 2)), if E' f z then c.anchorLaw (k + 1) f z else 0 := by
    have h1 := c.sum_histProb_succ_mul (k + 1) (fun p => if c.BadMass k w p then (1 : ℝ) else 0)
    unfold prob
    rw [show (∑ a : c.Hist (k + 2), if c.BadMass k w a then c.histProb (k + 2) a else 0) =
        ∑ a : c.Hist (k + 2), c.histProb (k + 2) a * if c.BadMass k w a then 1 else 0 from
        Finset.sum_congr rfl fun _ _ => by simp [mul_ite], h1]
    refine Finset.sum_congr rfl fun f _ => congrArg _ ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases he : E' f z
    · have hb : ∀ xv, c.BadMass k w (f, (z, xv)) := fun _ => he
      simp only [he, hb, ↓reduceIte, mul_one, (c.vecLaw_isProbDist (k + 1) f z).2]
    · have hb : ∀ xv, ¬ c.BadMass k w (f, (z, xv)) := fun _ => he
      simp only [he, hb, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  rw [hdrop, c.sum_histProb_succ_mul k]
  have hstep : ∀ f_k : c.Hist k,
      ∑ z_k : Fin (c.partSz (k + 1)), c.anchorLaw k f_k z_k *
        ∑ x_k : LVert c.H k → Option (Fin (c.partSz k)), c.vecLaw k f_k z_k x_k *
          ∑ z : Fin (c.partSz (k + 2)),
            (if E' (f_k, (z_k, x_k)) z then c.anchorLaw (k + 1) (f_k, (z_k, x_k)) z else 0) ≤
      c.eta := by
    intro f_k
    have hinner1 : ∀ z_k : Fin (c.partSz (k + 1)),
        ∑ x_k : LVert c.H k → Option (Fin (c.partSz k)), c.vecLaw k f_k z_k x_k *
          ∑ z : Fin (c.partSz (k + 2)),
            (if E' (f_k, (z_k, x_k)) z then c.anchorLaw (k + 1) (f_k, (z_k, x_k)) z else 0) =
        ∑ z : Fin (c.partSz (k + 2)), c.unifNbr (k + 1) z_k z *
          ∑ t : lparents c.H k w → Fin (c.partSz k),
            if c.IsValidTuple k f_k w t ∧ c.LowMass k f_k w t z then
              c.parentProd k f_k w z_k t else 0 := by
      intro z_k
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      trans c.unifNbr (k + 1) z_k z *
          ∑ x_k : LVert c.H k → Option (Fin (c.partSz k)),
            if E' (f_k, (z_k, x_k)) z then c.vecLaw k f_k z_k x_k else 0
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x_k _ => ?_
        change c.vecLaw k f_k z_k x_k *
            (if E' (f_k, (z_k, x_k)) z then c.unifNbr (k + 1) z_k z else 0) = _
        split_ifs <;> ring
      · rw [← Finset.mul_sum]
        refine congrArg (c.unifNbr (k + 1) z_k z * ·) ?_
        have hm := prod_marginal_exists (c.xLaw k f_k z_k) (c.xLaw_isProbDist k f_k z_k)
          (lparents c.H k w) (fun t => c.IsValidTuple k f_k w t ∧ c.LowMass k f_k w t z)
        refine (Finset.sum_congr (by ext; simp) fun x_k _ => ?_).trans
          (hm.trans (Finset.sum_congr (by ext; simp) fun t _ => ?_))
        · by_cases h : E' (f_k, (z_k, x_k)) z
          · have h' : ∃ t, matchesTuple (lparents c.H k w) x_k t ∧
                (c.IsValidTuple k f_k w t ∧ c.LowMass k f_k w t z) := h
            rw [ite_eq_left h, ite_eq_left h']; rfl
          · have h' : ¬ ∃ t, matchesTuple (lparents c.H k w) x_k t ∧
                (c.IsValidTuple k f_k w t ∧ c.LowMass k f_k w t z) := h
            rw [ite_eq_right h, ite_eq_right h']
        · by_cases h : c.IsValidTuple k f_k w t ∧ c.LowMass k f_k w t z
          · rw [ite_eq_left h, ite_eq_left h]; rfl
          · rw [ite_eq_right h, ite_eq_right h]
    simp_rw [hinner1]
    have hswap :
        ∑ z_k : Fin (c.partSz (k + 1)), c.anchorLaw k f_k z_k *
          ∑ z : Fin (c.partSz (k + 2)), c.unifNbr (k + 1) z_k z *
            ∑ t : lparents c.H k w → Fin (c.partSz k),
              (if c.IsValidTuple k f_k w t ∧ c.LowMass k f_k w t z then
                c.parentProd k f_k w z_k t else 0) =
        ∑ t : lparents c.H k w → Fin (c.partSz k),
          if c.IsValidTuple k f_k w t then
            ∑ z : Fin (c.partSz (k + 2)),
              if c.LowMass k f_k w t z then
                ∑ z_k : Fin (c.partSz (k + 1)),
                  c.anchorLaw k f_k z_k * c.parentProd k f_k w z_k t * c.unifNbr (k + 1) z_k z
              else 0
          else 0 := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      calc
        ∑ z : Fin (c.partSz (k + 2)), ∑ z_k : Fin (c.partSz (k + 1)),
            ∑ t : lparents c.H k w → Fin (c.partSz k),
              (if c.IsValidTuple k f_k w t ∧ c.LowMass k f_k w t z then
                c.anchorLaw k f_k z_k * (c.unifNbr (k + 1) z_k z * c.parentProd k f_k w z_k t)
              else 0)
            = ∑ z : Fin (c.partSz (k + 2)), ∑ t : lparents c.H k w → Fin (c.partSz k),
                ∑ z_k : Fin (c.partSz (k + 1)),
                  (if c.IsValidTuple k f_k w t ∧ c.LowMass k f_k w t z then
                    c.anchorLaw k f_k z_k * c.parentProd k f_k w z_k t * c.unifNbr (k + 1) z_k z
                  else 0) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z_k _ => ?_
              split_ifs <;> ring
        _ = _ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases hv : c.IsValidTuple k f_k w t
              · rw [ite_eq_left hv]
                refine Finset.sum_congr rfl fun z _ => ?_
                by_cases hl : c.LowMass k f_k w t z
                · rw [ite_eq_left hl]
                  exact Finset.sum_congr rfl fun z_k _ => ite_eq_left ⟨hv, hl⟩
                · rw [ite_eq_right hl]
                  exact Finset.sum_eq_zero fun z_k _ => ite_eq_right (fun h : _ ∧ _ => hl h.2)
              · rw [ite_eq_right hv]
                exact Finset.sum_eq_zero fun z _ =>
                  Finset.sum_eq_zero fun z_k _ => ite_eq_right (fun h : _ ∧ _ => hv h.1)
    rw [hswap]
    have hpn : (0 : ℝ) < (c.partSz (k + 2) : ℝ) := by exact_mod_cast c.partSz_pos (k + 2)
    have ht_le : ∀ t : lparents c.H k w → Fin (c.partSz k),
        c.IsValidTuple k f_k w t →
        (∑ z : Fin (c.partSz (k + 2)),
          if c.LowMass k f_k w t z then
            ∑ z_k : Fin (c.partSz (k + 1)),
              c.anchorLaw k f_k z_k * c.parentProd k f_k w z_k t * c.unifNbr (k + 1) z_k z
          else 0) ≤ c.eta * c.parentProb k f_k w t := by
      intro t hv
      have hbayes : ∀ z_k : Fin (c.partSz (k + 1)),
          c.anchorLaw k f_k z_k * c.parentProd k f_k w z_k t =
            c.parentProb k f_k w t * c.nextRef k f_k w t z_k := by
        intro z_k
        unfold Ctx.nextRef
        rw [ite_eq_left hv, mul_div_cancel₀ _ hv.1.ne']
      calc
        _ ≤ ∑ z : Fin (c.partSz (k + 2)),
              c.parentProb k f_k w t * (c.eta / (c.partSz (k + 2) : ℝ)) := by
            refine Finset.sum_le_sum fun z _ => ?_
            split_ifs with hl
            · simp_rw [hbayes, mul_assoc, ← Finset.mul_sum]
              refine mul_le_mul_of_nonneg_left ?_ hv.1.le
              calc
                ∑ z_k : Fin (c.partSz (k + 1)),
                    c.nextRef k f_k w t z_k * c.unifNbr (k + 1) z_k z
                    ≤ ∑ z_k : Fin (c.partSz (k + 1)),
                        c.nextRef k f_k w t z_k *
                          (if c.layerAdj (k + 1) z_k z then
                            (c.q * (c.partSz (k + 2) : ℝ))⁻¹ else 0) :=
                      Finset.sum_le_sum fun z_k _ =>
                        mul_le_mul_of_nonneg_left (c.unifNbr_le (k + 1) z_k z)
                          (c.nextRef_nonneg k f_k w t z_k)
                _ = (∑ z_k : Fin (c.partSz (k + 1)),
                        if c.layerAdj (k + 1) z_k z then c.nextRef k f_k w t z_k else 0) *
                      (c.q * (c.partSz (k + 2) : ℝ))⁻¹ := by
                      rw [Finset.sum_mul]
                      refine Finset.sum_congr rfl fun z_k _ => by simp [mul_ite, ite_mul]
                _ ≤ (c.eta * c.q) * (c.q * (c.partSz (k + 2) : ℝ))⁻¹ :=
                      mul_le_mul_of_nonneg_right hl.le (inv_nonneg.mpr (mul_nonneg c.hq.le hpn.le))
                _ = c.eta / (c.partSz (k + 2) : ℝ) := by
                      have hqne := c.hq.ne'
                      field_simp
            · exact mul_nonneg hv.1.le (div_nonneg c.eta_pos.le hpn.le)
        _ = c.eta * c.parentProb k f_k w t := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    calc
      _ ≤ ∑ t : lparents c.H k w → Fin (c.partSz k), c.eta * c.parentProb k f_k w t := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with hv
          · exact ht_le t hv
          · exact mul_nonneg c.eta_pos.le (c.parentProb_nonneg k f_k w t)
      _ = c.eta * ∑ t : lparents c.H k w → Fin (c.partSz k), c.parentProb k f_k w t := by
          rw [← Finset.mul_sum]
      _ ≤ c.eta * 1 := mul_le_mul_of_nonneg_left (c.sum_parentProb_le_one k f_k w) c.eta_pos.le
      _ = c.eta := mul_one _
  calc
    _ ≤ ∑ f_k : c.Hist k, c.histProb k f_k * c.eta :=
        Finset.sum_le_sum fun f_k _ => mul_le_mul_of_nonneg_left (hstep f_k)
          ((c.histProb_isProbDist k).1 f_k)
    _ = c.eta := by rw [← Finset.sum_mul, (c.histProb_isProbDist k).2, one_mul]

private def Ctx.AnyNone (c : Ctx) (f : c.Hist (c.d + 1)) : Prop :=
  ∃ (i : Fin (c.d + 1)) (w : LVert c.H i.val), c.getVec i.isLt f w = none

private lemma Ctx.prob_anyNone_lt (c : Ctx) :
    prob (c.histProb (c.d + 1)) c.AnyNone < 1 / 4 := by
  classical
  let Bad := (Σ k : Fin c.d, LVert c.H (k.val + 1)) ⊕ (Σ k : Fin c.d, LVert c.H (k.val + 1))
  let F : Bad → c.Hist (c.d + 1) → Prop
    | Sum.inl ⟨k, w⟩, f => c.BadTuple k.val w (c.truncHist (by omega) f)
    | Sum.inr ⟨k, w⟩, f =>
        if hk : k.val + 2 ≤ c.d + 1 then c.BadMass k.val w (c.truncHist hk f) else False
  have hcover : ∀ f : c.Hist (c.d + 1), 0 < c.histProb (c.d + 1) f → c.AnyNone f →
      ∃ b : Bad, F b f := by
    intro f hf ⟨i₀, w₀, hw₀⟩
    let P : ℕ → Prop := fun i => ∃ hi : i < c.d + 1, ∃ w : LVert c.H i, c.getVec hi f w = none
    have hexP : ∃ i, P i := ⟨i₀.val, i₀.isLt, w₀, hw₀⟩
    obtain ⟨i, ⟨hi, w, hwn⟩, hminP⟩ : ∃ i, P i ∧ ∀ k < i, ¬ P k :=
      ⟨Nat.find hexP, Nat.find_spec hexP, fun k hk => Nat.find_min hexP hk⟩
    have hmin : ∀ k < i, ∀ (hk : k < c.d + 1) (v : LVert c.H k), c.getVec hk f v ≠ none := by
      intro k hki hk v hvn
      exact hminP k hki ⟨hk, v, hvn⟩
    have hfp : 0 < c.histProb (i + 1) (c.truncHist hi f) := c.histProb_trunc_pos hi hf
    set fi : c.Hist i := (c.truncHist hi f).1
    set zi : Fin (c.partSz (i + 1)) := (c.truncHist hi f).2.1
    set xi : LVert c.H i → Option (Fin (c.partSz i)) := (c.truncHist hi f).2.2
    have hxi_w : xi w = none := hwn
    have hvec_pos : 0 < c.vecLaw i fi zi xi := by
      rcases eq_or_lt_of_le ((c.vecLaw_isProbDist i fi zi).1 xi) with h0 | hp
      · have hzero : c.histProb (i + 1) (c.truncHist hi f) = 0 := by
          change c.histProb i fi * c.anchorLaw i fi zi * c.vecLaw i fi zi xi = 0
          rw [← h0, mul_zero]
        linarith
      · exact hp
    have hx_pos : 0 < c.xLaw i fi zi w none := by
      rcases eq_or_lt_of_le ((c.xLaw_isProbDist i fi zi w).1 none) with h0 | hp
      · have : c.vecLaw i fi zi xi = 0 := Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hxi_w, ← h0])
        linarith
      · exact hp
    cases i with
    | zero =>
        exfalso
        have hd0 : 0 < c.d := by have := c.hd; omega
        unfold Ctx.xLaw Ctx.mkXLaw at hx_pos
        rw [ite_eq_left hd0] at hx_pos
        have hlt := condDist_none_pos (mul_pos c.eta_pos c.hq) hx_pos
        have hp0 : (0 : ℝ) < (c.partSz 0 : ℝ) := by exact_mod_cast c.partSz_pos 0
        have hsum_ge : c.q ≤ ∑ x : Fin (c.partSz 0),
            if c.layerAdj 0 x zi then c.refLaw 0 fi w x else 0 := by
          simp only [Ctx.refLaw, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          rw [← div_eq_mul_inv, le_div_iff₀ hp0]
          exact c.inDeg0_ge zi
        have heq : c.eta * c.q ≤ c.q := mul_le_of_le_one_left c.hq.le c.eta_le_one
        linarith
    | succ k =>
        have hkd : k < c.d := by omega
        have hklt : k < c.d + 1 := by omega
        let fk : c.Hist k := fi.1
        let zk : Fin (c.partSz (k + 1)) := fi.2.1
        let xk : LVert c.H k → Option (Fin (c.partSz k)) := fi.2.2
        have hxk_eq : xk = c.getVec hklt f := by
          have hfi_eq : fi = c.truncHist (by omega : k + 1 ≤ c.d + 1) f := by
            have := c.truncHist_succ (le_refl (k + 1)) fi (c.truncHist hi f).2
            rw [c.truncHist_refl, Prod.mk.eta, c.truncHist_trans] at this
            exact this.symm
          exact congrArg (fun p : c.Hist (k + 1) => p.2.2) hfi_eq
        have hall : ∀ v : lparents c.H k w, (xk v.1).isSome := by
          intro v
          rw [Option.isSome_iff_ne_none, hxk_eq]
          exact hmin k (Nat.lt_succ_self k) hklt v.1
        let t : lparents c.H k w → Fin (c.partSz k) := fun v => (xk v.1).get (hall v)
        have hmt : matchesTuple (lparents c.H k w) xk t := fun v => (Option.some_get _).symm
        by_cases hval : c.IsValidTuple k fk w t
        · have hk1 : k + 1 < c.d := by
            by_contra hge
            unfold Ctx.xLaw Ctx.mkXLaw at hx_pos
            rw [ite_eq_right hge] at hx_pos
            have hlt := condDist_none_pos zero_lt_one hx_pos
            have hfi_eta : fi = (fk, (zk, xk)) := rfl
            rw [hfi_eta, c.refLaw_succ_eq_of_matches k fk zk xk w hmt] at hlt
            simp only [↓reduceIte, c.nextRef_sum_eq_one k fk w hval, lt_self_iff_false] at hlt
          refine ⟨Sum.inr ⟨⟨k, hkd⟩, w⟩, ?_⟩
          have hk2 : k + 2 ≤ c.d + 1 := by omega
          simp only [F, hk2, ↓reduceDIte]
          unfold Ctx.BadMass
          refine ⟨t, ?_, ?_, ?_⟩
          · exact hmt
          · exact hval
          · unfold Ctx.xLaw Ctx.mkXLaw at hx_pos
            rw [ite_eq_left hk1] at hx_pos
            have hlt := condDist_none_pos (mul_pos c.eta_pos c.hq) hx_pos
            have hfi_eta : fi = (fk, (zk, xk)) := rfl
            rw [hfi_eta, c.refLaw_succ_eq_of_matches k fk zk xk w hmt] at hlt
            exact hlt
        · refine ⟨Sum.inl ⟨⟨k, hkd⟩, w⟩, ?_⟩
          have hfi_eq : fi = c.truncHist (by omega : k + 1 ≤ c.d + 1) f := by
            have := c.truncHist_succ (le_refl (k + 1)) fi (c.truncHist hi f).2
            rw [c.truncHist_refl, Prod.mk.eta, c.truncHist_trans] at this
            exact this.symm
          simp only [F, Ctx.BadTuple, ← hfi_eq]
          exact ⟨t, hmt, hval⟩
  have hbound : prob (c.histProb (c.d + 1)) c.AnyNone ≤ ∑ b : Bad, prob (c.histProb (c.d + 1)) (F b) :=
    prob_iUnion_le (c.histProb_isProbDist _).1 hcover
  have heach : ∀ b : Bad, prob (c.histProb (c.d + 1)) (F b) ≤ c.eta := by
    rintro (⟨k, w⟩ | ⟨k, w⟩)
    · simpa [F, c.prob_trunc] using c.prob_badTuple_le k.val w
    · dsimp only [F]
      split_ifs with hk
      · rw [c.prob_trunc hk]
        exact c.prob_badMass_le k.val w
      · simp [prob, c.eta_pos.le]
  have hcard_le : Fintype.card (Σ k : Fin c.d, LVert c.H (k.val + 1)) ≤ c.hCard := by
    let g : (Σ k : Fin c.d, LVert c.H (k.val + 1)) → c.H.PlusVert :=
      fun ⟨k, w⟩ => Sum.inr ⟨k.succ, ⟨w.val, by
        have hw : w.val < c.H.sz ⟨k.val + 1, k.succ.isLt⟩ := by
          simpa [lsz, k.succ.isLt] using w.isLt
        exact hw⟩⟩
    have hginj : Function.Injective g := by
      rintro ⟨k₁, w₁⟩ ⟨k₂, w₂⟩ heq
      simp only [g, Sum.inr.injEq, Sigma.mk.inj_iff] at heq
      obtain ⟨hk, hw⟩ := heq
      have hk' : k₁ = k₂ := Fin.succ_injective _ hk
      subst hk'
      simp only [heq_eq_eq, Fin.mk.injEq] at hw
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hw))
    exact Fintype.card_le_of_injective g hginj
  calc
    prob (c.histProb (c.d + 1)) c.AnyNone
        ≤ ∑ _b : Bad, c.eta := hbound.trans (Finset.sum_le_sum fun b _ => heach b)
    _ = (Fintype.card Bad : ℝ) * c.eta := by simp [nsmul_eq_mul]
    _ = 2 * (Fintype.card (Σ k : Fin c.d, LVert c.H (k.val + 1)) : ℝ) * c.eta := by
          simp only [Bad, Fintype.card_sum, Nat.cast_add]; ring
    _ ≤ 2 * (c.hCard : ℝ) * c.eta := by
          have : (Fintype.card (Σ k : Fin c.d, LVert c.H (k.val + 1)) : ℝ) ≤ (c.hCard : ℝ) := by
            exact_mod_cast hcard_le
          nlinarith [c.eta_pos]
    _ < 1 / 4 := by
          unfold Ctx.eta
          rw [show 2 * (c.hCard : ℝ) * (9 * ((c.hCard : ℝ) + 1))⁻¹ =
              2 * (c.hCard : ℝ) / (9 * ((c.hCard : ℝ) + 1)) by ring]
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ (c.hCard : ℝ) := Nat.cast_nonneg _
          linarith

/-! #### Atom bounds `(A6)`–`(A8)` and collision probability -/

private def Ctx.refExp (c : Ctx) (i : ℕ) : ℕ :=
  (if h : 0 < i ∧ i - 1 < c.d then c.rb ⟨i - 1, h.2⟩ else 0) + (if 2 ≤ i then 1 else 0)

private lemma Ctx.refLaw_atom_le (c : Ctx) {i : ℕ} (hi : i ≤ c.d) :
    ∀ (f : c.Hist i) (w : LVert c.H i) (x : Fin (c.partSz i)),
      c.refLaw i f w x ≤ c.eta⁻¹ ^ (c.maxRb + 1) / ((c.partSz i : ℝ) * c.q ^ c.refExp i) := by
  have heta_inv_ge : 1 ≤ c.eta⁻¹ := one_le_inv₀ c.eta_pos |>.mpr c.eta_le_one
  cases i with
  | zero =>
      intro f w x
      have hp0 : (0 : ℝ) < (c.partSz 0 : ℝ) := by exact_mod_cast c.partSz_pos 0
      simp only [Ctx.refLaw, Ctx.refExp, lt_self_iff_false, false_and, ↓reduceDIte,
        show ¬ (2 ≤ 0) by omega, ↓reduceIte, add_zero, pow_zero, mul_one]
      rw [← one_div]
      exact div_le_div_of_nonneg_right (one_le_pow₀ heta_inv_ge) hp0.le
  | succ k =>
      classical
      rintro ⟨f_k, ⟨z_k, x_k⟩⟩ w x
      have hkd : k < c.d := by omega
      have heta0 : 0 < c.eta := c.eta_pos
      have hq0 : 0 < c.q := c.hq
      have hden_pos : 0 < (c.partSz (k + 1) : ℝ) * c.q ^ c.refExp (k + 1) :=
        mul_pos (by exact_mod_cast c.partSz_pos (k + 1)) (pow_pos c.hq _)
      by_cases hex : ∃ t, matchesTuple (lparents c.H k w) x_k t
      · obtain ⟨t, ht⟩ := hex
        rw [c.refLaw_succ_eq_of_matches k f_k z_k x_k w ht]
        unfold Ctx.nextRef
        split_ifs with hv
        · set j : ℕ := (lparents c.H k w).card
          have hj_le_rb : j ≤ c.rb ⟨k, hkd⟩ := lparents_card_le c.hH hkd w
          have hj_le_R : j ≤ c.maxRb := hj_le_rb.trans (Finset.le_sup (f := c.rb) (Finset.mem_univ _))
          have hprod_le : c.parentProd k f_k w x t ≤
              (c.eta * c.q)⁻¹ ^ j * c.parentRefProb k f_k w t := by
            calc
              c.parentProd k f_k w x t
                  ≤ ∏ v : lparents c.H k w, (c.eta * c.q)⁻¹ * c.refLaw k f_k v.1 (t v) := by
                    refine prod_le_prod_of_nonneg Finset.univ
                      (fun v : lparents c.H k w => c.xLaw k f_k x v.1 (some (t v)))
                      (fun v : lparents c.H k w => (c.eta * c.q)⁻¹ * c.refLaw k f_k v.1 (t v))
                      (fun v _ => (c.xLaw_isProbDist k f_k x v.1).1 _)
                      (fun v _ => ?_)
                    unfold Ctx.xLaw Ctx.mkXLaw
                    rw [ite_eq_left hkd]
                    exact condDist_some_le _ (c.refLaw_nonneg_and_sum k f_k v.1).1 _
                      (mul_pos c.eta_pos c.hq) (t v)
              _ = (c.eta * c.q)⁻¹ ^ j * c.parentRefProb k f_k w t := by
                    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                      Fintype.card_coe]
                    rfl
          have hratio : c.parentProd k f_k w x t / c.parentProb k f_k w t ≤
              (c.eta * c.q)⁻¹ ^ j * c.eta⁻¹ := by
            rw [div_le_iff₀ hv.1]
            have h1 : (c.eta * c.q)⁻¹ ^ j * c.parentRefProb k f_k w t ≤
                (c.eta * c.q)⁻¹ ^ j * (c.eta⁻¹ * c.parentProb k f_k w t) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← div_eq_inv_mul, le_div_iff₀' c.eta_pos]
              exact hv.2
            linarith
          have hanc := c.anchorLaw_le k f_k x
          have hq_exp : c.refExp (k + 1) = c.rb ⟨k, hkd⟩ + (if 2 ≤ k + 1 then 1 else 0) := by
            unfold Ctx.refExp
            simp [hkd]
          have hq_le : c.q ^ c.refExp (k + 1) ≤ c.q ^ (j + (if 2 ≤ k + 1 then 1 else 0)) := by
            rw [hq_exp]
            exact pow_le_pow_of_le_one c.hq.le c.hq1 (by omega)
          have heta_le : c.eta⁻¹ ^ (j + 1) ≤ c.eta⁻¹ ^ (c.maxRb + 1) :=
            pow_le_pow_right₀ heta_inv_ge (by omega)
          have hqne : c.q ≠ 0 := c.hq.ne'
          have hps_pos : (0 : ℝ) < (c.partSz (k + 1) : ℝ) := by exact_mod_cast c.partSz_pos (k + 1)
          have hcomb :
              (1 / ((c.partSz (k + 1) : ℝ) * c.q ^ (if 2 ≤ k + 1 then 1 else 0))) *
                ((c.eta * c.q)⁻¹ ^ j * c.eta⁻¹) =
              c.eta⁻¹ ^ (j + 1) /
                ((c.partSz (k + 1) : ℝ) * c.q ^ (j + (if 2 ≤ k + 1 then 1 else 0))) := by
            rw [mul_inv, mul_pow, pow_succ, pow_add]
            field_simp
            rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero j hqne)]
          calc
            c.anchorLaw k f_k x * c.parentProd k f_k w x t / c.parentProb k f_k w t
                = c.anchorLaw k f_k x * (c.parentProd k f_k w x t / c.parentProb k f_k w t) := by
                  rw [mul_div_assoc]
            _ ≤ (1 / ((c.partSz (k + 1) : ℝ) * c.q ^ (if 2 ≤ k + 1 then 1 else 0))) *
                  ((c.eta * c.q)⁻¹ ^ j * c.eta⁻¹) :=
                  mul_le_mul hanc hratio
                    (div_nonneg (c.parentProd_nonneg k f_k w x t) hv.1.le) (by positivity)
            _ = c.eta⁻¹ ^ (j + 1) /
                  ((c.partSz (k + 1) : ℝ) * c.q ^ (j + (if 2 ≤ k + 1 then 1 else 0))) := hcomb
            _ ≤ c.eta⁻¹ ^ (c.maxRb + 1) / ((c.partSz (k + 1) : ℝ) * c.q ^ c.refExp (k + 1)) := by
                  exact div_le_div₀ (by positivity) heta_le hden_pos
                    (mul_le_mul_of_nonneg_left hq_le hps_pos.le)
        · positivity
      · simp only [Ctx.refLaw, hex, ↓reduceDIte]
        positivity

private noncomputable def Ctx.atomConst (c : Ctx) : ℝ := c.eta⁻¹ ^ (c.maxRb + 2)

private noncomputable def Ctx.scaleMin (c : Ctx) : ℝ :=
  min ((c.A : ℝ) * c.q ^ evenAdjMax c.rb) ((c.B : ℝ) * c.q ^ oddAdjMax c.rb)

private lemma Ctx.scaleMin_pos (c : Ctx) : 0 < c.scaleMin :=
  lt_min (mul_pos (by exact_mod_cast c.hA) (pow_pos c.hq _))
    (mul_pos (by exact_mod_cast c.hB) (pow_pos c.hq _))

private lemma Ctx.atomConst_pos (c : Ctx) : 0 < c.atomConst :=
  pow_pos (inv_pos.mpr c.eta_pos) _

private lemma Ctx.scaleMin_le_layer (c : Ctx) (i : Fin (c.d + 1)) :
    c.scaleMin ≤ (c.partSz i.val : ℝ) * c.q ^ adjBound c.rb i := by
  by_cases hi : i.val % 2 = 0
  · have hle : adjBound c.rb i ≤ evenAdjMax c.rb :=
      Finset.le_sup (f := adjBound c.rb) (by simp [hi])
    have hps : c.partSz i.val = c.A := by simp [Ctx.partSz, hi]
    rw [hps]
    exact (min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one c.hq.le c.hq1 hle) (Nat.cast_nonneg _))
  · have hi1 : i.val % 2 = 1 := by omega
    have hle : adjBound c.rb i ≤ oddAdjMax c.rb :=
      Finset.le_sup (f := adjBound c.rb) (by simp [hi1])
    have hps : c.partSz i.val = c.B := by simp [Ctx.partSz, hi]
    rw [hps]
    exact (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one c.hq.le c.hq1 hle) (Nat.cast_nonneg _))

private lemma Ctx.xLaw_atom_le (c : Ctx) {i : ℕ} (hi : i ≤ c.d)
    (f : c.Hist i) (z : Fin (c.partSz (i + 1))) (w : LVert c.H i) (x : Fin (c.partSz i)) :
    c.xLaw i f z w (some x) ≤ c.atomConst / c.scaleMin := by
  have heta_inv_ge : 1 ≤ c.eta⁻¹ := one_le_inv₀ c.eta_pos |>.mpr c.eta_le_one
  have href := c.refLaw_atom_le hi f w x
  have hlt : i < c.d + 1 := by omega
  have hscale := c.scaleMin_le_layer ⟨i, hlt⟩
  have hadj : adjBound c.rb ⟨i, hlt⟩ = c.refExp i + (if i < c.d then 1 else 0) := by
    unfold adjBound Ctx.refExp
    by_cases h0 : 0 < i
    · have hsub : i - 1 < c.d := by omega
      simp [h0, hsub]
    · simp [h0]
  unfold Ctx.xLaw Ctx.mkXLaw
  split_ifs with hid
  · have heta0 : 0 < c.eta := c.eta_pos
    have hq0 : 0 < c.q := c.hq
    have h1 := condDist_some_le _ (c.refLaw_nonneg_and_sum i f w).1
      (fun y => c.layerAdj i y z) (mul_pos heta0 hq0) x
    have h2 : (c.eta * c.q)⁻¹ * (c.eta⁻¹ ^ (c.maxRb + 1) / ((c.partSz i : ℝ) * c.q ^ c.refExp i)) =
        c.atomConst / ((c.partSz i : ℝ) * c.q ^ adjBound c.rb ⟨i, hlt⟩) := by
      rw [hadj, ite_eq_left hid, Ctx.atomConst, pow_succ c.eta⁻¹, pow_succ c.q,
        div_eq_mul_inv, div_eq_mul_inv]
      simp only [mul_inv]
      ring
    calc
      condDist (c.refLaw i f w) (fun x => c.layerAdj i x z) (c.eta * c.q) (some x)
          ≤ (c.eta * c.q)⁻¹ * c.refLaw i f w x := h1
      _ ≤ (c.eta * c.q)⁻¹ * (c.eta⁻¹ ^ (c.maxRb + 1) / ((c.partSz i : ℝ) * c.q ^ c.refExp i)) :=
            mul_le_mul_of_nonneg_left href (by positivity)
      _ = c.atomConst / ((c.partSz i : ℝ) * c.q ^ adjBound c.rb ⟨i, hlt⟩) := h2
      _ ≤ c.atomConst / c.scaleMin :=
            div_le_div_of_nonneg_left c.atomConst_pos.le c.scaleMin_pos hscale
  · have h1 := condDist_some_le _ (c.refLaw_nonneg_and_sum i f w).1 (fun _ => True) zero_lt_one x
    rw [hadj, ite_eq_right hid, add_zero] at hscale
    rw [inv_one, one_mul] at h1
    have hpow : c.eta⁻¹ ^ (c.maxRb + 1) ≤ c.atomConst := by
      unfold Ctx.atomConst
      exact pow_le_pow_right₀ heta_inv_ge (by omega)
    exact h1.trans (href.trans (div_le_div₀ c.atomConst_pos.le hpow c.scaleMin_pos hscale))

private lemma Ctx.anchorLaw_atom_le (c : Ctx) {k : ℕ} (hk : k < c.d)
    (f : c.Hist k) (z : Fin (c.partSz (k + 1))) :
    c.anchorLaw k f z ≤ c.atomConst / c.scaleMin := by
  have heta_inv_ge : 1 ≤ c.eta⁻¹ := one_le_inv₀ c.eta_pos |>.mpr c.eta_le_one
  have h1 := c.anchorLaw_le k f z
  have hscale := c.scaleMin_le_layer ⟨k + 1, by omega⟩
  have hexp : (if 2 ≤ k + 1 then 1 else 0) ≤ adjBound c.rb ⟨k + 1, by omega⟩ := by
    unfold adjBound; dsimp only; omega
  have hqle : c.q ^ adjBound c.rb ⟨k + 1, by omega⟩ ≤ c.q ^ (if 2 ≤ k + 1 then 1 else 0) :=
    pow_le_pow_of_le_one c.hq.le c.hq1 hexp
  have hden : c.scaleMin ≤ (c.partSz (k + 1) : ℝ) * c.q ^ (if 2 ≤ k + 1 then 1 else 0) :=
    hscale.trans (mul_le_mul_of_nonneg_left hqle (Nat.cast_nonneg _))
  exact h1.trans (div_le_div₀ c.atomConst_pos.le (one_le_pow₀ heta_inv_ge) c.scaleMin_pos hden)

private def Ctx.toLVert (c : Ctx) (i : Fin (c.d + 1)) (w : Fin (c.H.sz i)) : LVert c.H i.val :=
  ⟨w.val, by simp [lsz, i.isLt]⟩

private def Ctx.embedVal (c : Ctx) (f : c.Hist (c.d + 1)) :
    c.H.PlusVert → Option (Fin c.A ⊕ Fin c.B)
  | Sum.inl k => some (c.toHost (k.val + 1) (c.getAnchor (Nat.lt_succ_of_lt k.isLt) f))
  | Sum.inr ⟨i, w⟩ => (c.getVec i.isLt f (c.toLVert i w)).map (c.toHost i.val)

private lemma Ctx.prob_vec_eq_target_le (c : Ctx) {i : ℕ} (hi : i ≤ c.d)
    (w : LVert c.H i) (target : c.Hist i → Option (Fin c.A ⊕ Fin c.B)) :
    prob (c.histProb (i + 1))
      (fun p => ∃ x, target p.1 = some x ∧ (p.2.2 w).map (c.toHost i) = some x) ≤
      c.atomConst / c.scaleMin := by
  classical
  have hB0 : 0 ≤ c.atomConst / c.scaleMin := div_nonneg c.atomConst_pos.le c.scaleMin_pos.le
  refine c.prob_succ_le_of_step i _ _ fun f z => ?_
  dsimp only [prob]
  cases target f with
  | none =>
      simp only [reduceCtorEq, false_and, exists_false, ↓reduceIte, Finset.sum_const_zero, hB0]
  | some b =>
      by_cases hex : ∃ a₀ : Fin (c.partSz i), c.toHost i a₀ = b
      · obtain ⟨a₀, rfl⟩ := hex
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun xv _ => ?_))
          ((prod_single_marginal (c.xLaw i f z) (c.xLaw_isProbDist i f z) w (some a₀)).le.trans
            (c.xLaw_atom_le hi f z w a₀))
        by_cases hxw : xv w = some a₀
        · have hp : ∃ x, some (c.toHost i a₀) = some x ∧ (xv w).map (c.toHost i) = some x :=
            ⟨c.toHost i a₀, rfl, by simp [hxw]⟩
          rw [ite_eq_left hp, ite_eq_left hxw]; rfl
        · have hp : ¬ ∃ x, some (c.toHost i a₀) = some x ∧ (xv w).map (c.toHost i) = some x := by
            rintro ⟨x, hx1, hx2⟩
            cases hx1
            cases hv : xv w with
            | none => simp [hv] at hx2
            | some a =>
                simp only [hv, Option.map_some, Option.some.injEq] at hx2
                exact hxw (hv.trans (congrArg some (c.toHost_injective i hx2)))
          simp only [hp, hxw, ↓reduceIte]
      · push Not at hex
        refine le_trans (le_of_eq (Finset.sum_eq_zero fun xv _ => ite_eq_right ?_)) hB0
        rintro ⟨x, hx1, hx2⟩
        cases hx1
        cases hxw : xv w with
        | none => simp [hxw] at hx2
        | some a =>
            simp only [hxw, Option.map_some, Option.some.injEq] at hx2
            exact hex a hx2

private lemma Ctx.prob_anchor_eq_target_le (c : Ctx) {k : ℕ} (hk : k < c.d)
    (target : c.Hist k → Option (Fin c.A ⊕ Fin c.B)) :
    prob (c.histProb (k + 1))
      (fun p => target p.1 = some (c.toHost (k + 1) p.2.1)) ≤
      c.atomConst / c.scaleMin := by
  classical
  have hB0 : 0 ≤ c.atomConst / c.scaleMin := div_nonneg c.atomConst_pos.le c.scaleMin_pos.le
  refine c.prob_succ_le_of_anchor k (fun f z => target f = some (c.toHost (k + 1) z)) _ fun f => ?_
  cases htg : target f with
  | none => simp [prob, hB0]
  | some b =>
      unfold prob
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
        (sum_ite_inj_le (c.toHost (k + 1)) (c.toHost_injective (k + 1)) b
          (c.anchorLaw k f) (c.atomConst / c.scaleMin) hB0 (c.anchorLaw_atom_le hk f))
      by_cases heq : b = c.toHost (k + 1) a
      · simp only [heq, ↓reduceIte]
      · simp only [Option.some.injEq, heq, ↓reduceIte]

private lemma Ctx.prob_pair_collision_le (c : Ctx) {u₁ u₂ : c.H.PlusVert} (hne : u₁ ≠ u₂) :
    prob (c.histProb (c.d + 1))
      (fun f => ∃ x, c.embedVal f u₁ = some x ∧ c.embedVal f u₂ = some x) ≤
      c.atomConst / c.scaleMin := by
  classical
  have hB0 : 0 ≤ c.atomConst / c.scaleMin := div_nonneg c.atomConst_pos.le c.scaleMin_pos.le
  have hanc_anc : ∀ {k₁ k₂ : Fin c.d}, k₁.val < k₂.val →
      prob (c.histProb (c.d + 1))
        (fun f => ∃ x, c.embedVal f (Sum.inl k₁) = some x ∧ c.embedVal f (Sum.inl k₂) = some x) ≤
        c.atomConst / c.scaleMin := by
    intro k₁ k₂ hlt
    have htr : k₂.val + 1 ≤ c.d + 1 := by omega
    have h := c.prob_anchor_eq_target_le k₂.isLt
      (fun f => some (c.toHost (k₁.val + 1) (c.getAnchor hlt f)))
    rw [← c.prob_trunc htr] at h
    refine (prob_mono (c.histProb_isProbDist _).1 ?_).trans h
    intro f ⟨x, hx1, hx2⟩
    simp only [Ctx.embedVal, Option.some.injEq] at hx1 hx2
    have ha1 : c.getAnchor hlt (c.truncHist htr f).1 =
        c.getAnchor (Nat.lt_succ_of_lt k₁.isLt) f := by
      have h1 : (c.truncHist htr f).1 = c.truncHist (by omega : k₂.val ≤ c.d + 1) f := by
        have := c.truncHist_succ (le_refl k₂.val) (c.truncHist htr f).1 (c.truncHist htr f).2
        rw [c.truncHist_refl, Prod.mk.eta, c.truncHist_trans] at this
        exact this.symm
      rw [h1]
      exact congrArg Prod.fst (c.getStep_trunc hlt _ f)
    have ha2 : (c.truncHist htr f).2.1 = c.getAnchor (Nat.lt_succ_of_lt k₂.isLt) f := rfl
    rw [ha1, ha2, hx1, hx2]
  have hanc_vert : ∀ (k : Fin c.d) (v : c.H.Vert),
      prob (c.histProb (c.d + 1))
        (fun f => ∃ x, c.embedVal f (Sum.inl k) = some x ∧ c.embedVal f (Sum.inr v) = some x) ≤
        c.atomConst / c.scaleMin := by
    rintro k ⟨i, w⟩
    rcases lt_trichotomy k.val i.val with hlt | heq | hgt
    · have htr : i.val + 1 ≤ c.d + 1 := by omega
      have h := c.prob_vec_eq_target_le (by omega : i.val ≤ c.d) (c.toLVert i w)
        (fun f => some (c.toHost (k.val + 1) (c.getAnchor hlt f)))
      rw [← c.prob_trunc htr] at h
      refine (prob_mono (c.histProb_isProbDist _).1 ?_).trans h
      intro f ⟨x, hx1, hx2⟩
      refine ⟨x, ?_, hx2⟩
      have ha1 : c.getAnchor hlt (c.truncHist htr f).1 =
          c.getAnchor (Nat.lt_succ_of_lt k.isLt) f := by
        have h1 : (c.truncHist htr f).1 = c.truncHist (by omega : i.val ≤ c.d + 1) f := by
          have := c.truncHist_succ (le_refl i.val) (c.truncHist htr f).1 (c.truncHist htr f).2
          rw [c.truncHist_refl, Prod.mk.eta, c.truncHist_trans] at this
          exact this.symm
        rw [h1]
        exact congrArg Prod.fst (c.getStep_trunc hlt _ f)
      rw [ha1]
      exact hx1
    · have hzero : prob (c.histProb (c.d + 1))
          (fun f => ∃ x, c.embedVal f (Sum.inl k) = some x ∧
            c.embedVal f (Sum.inr ⟨i, w⟩) = some x) = 0 := by
        unfold prob
        refine Finset.sum_eq_zero fun f _ => ite_eq_right ?_
        rintro ⟨x, hx1, hx2⟩
        simp only [Ctx.embedVal, Option.some.injEq] at hx1
        cases hx1
        cases hv : c.getVec i.isLt f (c.toLVert i w) with
        | none => simp [Ctx.embedVal, hv] at hx2
        | some a =>
            simp only [Ctx.embedVal, hv, Option.map_some, Option.some.injEq] at hx2
            have hcast : ∀ (m n : ℕ) (h : m = n) (u : Fin (c.partSz (m + 1))),
                c.toHost (n + 1) ⟨u.val, by rw [← h]; exact u.isLt⟩ = c.toHost (m + 1) u := by
              rintro m _ rfl _; rfl
            exact c.toHost_ne_succ i.val
              ⟨(c.getAnchor (Nat.lt_succ_of_lt k.isLt) f).val, by
                rw [← heq]; exact (c.getAnchor (Nat.lt_succ_of_lt k.isLt) f).isLt⟩
              a ((hcast k.val i.val heq _).trans hx2.symm)
      linarith
    · have htr : k.val + 1 ≤ c.d + 1 := by omega
      have h := c.prob_anchor_eq_target_le k.isLt
        (fun f => (c.getVec hgt f (c.toLVert i w)).map (c.toHost i.val))
      rw [← c.prob_trunc htr] at h
      refine (prob_mono (c.histProb_isProbDist _).1 ?_).trans h
      intro f ⟨x, hx1, hx2⟩
      simp only [Ctx.embedVal, Option.some.injEq] at hx1
      have hv1 : c.getVec hgt (c.truncHist htr f).1 = c.getVec i.isLt f := by
        have h1 : (c.truncHist htr f).1 = c.truncHist (by omega : k.val ≤ c.d + 1) f := by
          have := c.truncHist_succ (le_refl k.val) (c.truncHist htr f).1 (c.truncHist htr f).2
          rw [c.truncHist_refl, Prod.mk.eta, c.truncHist_trans] at this
          exact this.symm
        rw [h1]
        exact congrArg Prod.snd (c.getStep_trunc hgt _ f)
      have ha2 : (c.truncHist htr f).2.1 = c.getAnchor (Nat.lt_succ_of_lt k.isLt) f := rfl
      rw [hv1, ha2, hx1]
      exact hx2
  have hvert_lt : ∀ {i₁ i₂ : Fin (c.d + 1)} (w₁ : Fin (c.H.sz i₁)) (w₂ : Fin (c.H.sz i₂)),
      i₁.val < i₂.val →
      prob (c.histProb (c.d + 1))
        (fun f => ∃ x, c.embedVal f (Sum.inr ⟨i₁, w₁⟩) = some x ∧
          c.embedVal f (Sum.inr ⟨i₂, w₂⟩) = some x) ≤
        c.atomConst / c.scaleMin := by
    intro i₁ i₂ w₁ w₂ hlt
    have htr : i₂.val + 1 ≤ c.d + 1 := by omega
    have h := c.prob_vec_eq_target_le (by omega : i₂.val ≤ c.d) (c.toLVert i₂ w₂)
      (fun f => (c.getVec hlt f (c.toLVert i₁ w₁)).map (c.toHost i₁.val))
    rw [← c.prob_trunc htr] at h
    refine (prob_mono (c.histProb_isProbDist _).1 ?_).trans h
    intro f ⟨x, hx1, hx2⟩
    refine ⟨x, ?_, hx2⟩
    have hv1 : c.getVec hlt (c.truncHist htr f).1 = c.getVec i₁.isLt f := by
      have h1 : (c.truncHist htr f).1 = c.truncHist (by omega : i₂.val ≤ c.d + 1) f := by
        have := c.truncHist_succ (le_refl i₂.val) (c.truncHist htr f).1 (c.truncHist htr f).2
        rw [c.truncHist_refl, Prod.mk.eta, c.truncHist_trans] at this
        exact this.symm
      rw [h1]
      exact congrArg Prod.snd (c.getStep_trunc hlt _ f)
    rw [hv1]
    exact hx1
  rcases u₁ with k₁ | ⟨i₁, w₁⟩ <;> rcases u₂ with k₂ | ⟨i₂, w₂⟩
  · have hkn : k₁.val ≠ k₂.val := fun h => hne (congrArg Sum.inl (Fin.ext h))
    rcases lt_or_gt_of_ne hkn with hlt | hgt
    · exact hanc_anc hlt
    · exact (prob_mono (c.histProb_isProbDist _).1 fun _ ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩).trans
        (hanc_anc hgt)
  · exact hanc_vert k₁ ⟨i₂, w₂⟩
  · exact (prob_mono (c.histProb_isProbDist _).1 fun _ ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩).trans
      (hanc_vert k₂ ⟨i₁, w₁⟩)
  · rcases lt_trichotomy i₁.val i₂.val with hlt | heq | hgt
    · exact hvert_lt w₁ w₂ hlt
    · have hi : i₁ = i₂ := Fin.ext heq
      subst hi
      have hwn : c.toLVert i₁ w₁ ≠ c.toLVert i₁ w₂ := fun h =>
        hne (by
          simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and]
          exact Fin.ext (by simpa [Ctx.toLVert] using h))
      have htr : i₁.val + 1 ≤ c.d + 1 := by omega
      have hstep : prob (c.histProb (i₁.val + 1))
          (fun p => ∃ a : Fin (c.partSz i₁.val),
            p.2.2 (c.toLVert i₁ w₁) = some a ∧ p.2.2 (c.toLVert i₁ w₂) = some a) ≤
          c.atomConst / c.scaleMin := by
        refine c.prob_succ_le_of_step i₁.val _ _ fun f z => ?_
        have hpart : prob (c.vecLaw i₁.val f z)
            (fun xv => ∃ a : Fin (c.partSz i₁.val),
              xv (c.toLVert i₁ w₁) = some a ∧ xv (c.toLVert i₁ w₂) = some a) ≤
            ∑ a : Fin (c.partSz i₁.val),
              prob (c.vecLaw i₁.val f z)
                (fun xv => xv (c.toLVert i₁ w₁) = some a ∧ xv (c.toLVert i₁ w₂) = some a) :=
          prob_iUnion_le (c.vecLaw_isProbDist _ _ _).1 fun _ _ h => h
        calc
          _ ≤ ∑ a : Fin (c.partSz i₁.val),
                c.xLaw i₁.val f z (c.toLVert i₁ w₁) (some a) *
                  c.xLaw i₁.val f z (c.toLVert i₁ w₂) (some a) := by
              refine hpart.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
              unfold prob
              refine (Finset.sum_congr rfl fun xv _ => ?_).trans
                (prod_pair_marginal (c.xLaw i₁.val f z) (c.xLaw_isProbDist i₁.val f z) hwn
                  (some a) (some a))
              by_cases hp : xv (c.toLVert i₁ w₁) = some a ∧ xv (c.toLVert i₁ w₂) = some a <;>
                simp only [hp, ↓reduceIte, Ctx.vecLaw]
          _ ≤ ∑ a : Fin (c.partSz i₁.val),
                c.xLaw i₁.val f z (c.toLVert i₁ w₁) (some a) * (c.atomConst / c.scaleMin) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                (c.xLaw_atom_le (by omega) f z (c.toLVert i₁ w₂) a)
                ((c.xLaw_isProbDist _ _ _ _).1 _)
          _ = (∑ a : Fin (c.partSz i₁.val),
                c.xLaw i₁.val f z (c.toLVert i₁ w₁) (some a)) * (c.atomConst / c.scaleMin) := by
              rw [← Finset.sum_mul]
          _ ≤ 1 * (c.atomConst / c.scaleMin) := by
              refine mul_le_mul_of_nonneg_right ?_ hB0
              have hs := (c.xLaw_isProbDist i₁.val f z (c.toLVert i₁ w₁)).2
              rw [Fintype.sum_option] at hs
              linarith [(c.xLaw_isProbDist i₁.val f z (c.toLVert i₁ w₁)).1 none]
          _ = c.atomConst / c.scaleMin := one_mul _
      rw [← c.prob_trunc htr] at hstep
      refine (prob_mono (c.histProb_isProbDist _).1 ?_).trans hstep
      intro f ⟨x, hx1, hx2⟩
      simp only [Ctx.embedVal] at hx1 hx2
      cases h1 : c.getVec i₁.isLt f (c.toLVert i₁ w₁) with
      | none => simp [h1] at hx1
      | some a₁ =>
          cases h2 : c.getVec i₁.isLt f (c.toLVert i₁ w₂) with
          | none => simp [h2] at hx2
          | some a₂ =>
              simp only [h1, Option.map_some, Option.some.injEq] at hx1
              simp only [h2, Option.map_some, Option.some.injEq] at hx2
              have ha : a₁ = a₂ := c.toHost_injective i₁.val (hx1.trans hx2.symm)
              subst ha
              exact ⟨a₁, h1, h2⟩
    · exact (prob_mono (c.histProb_isProbDist _).1 fun _ ⟨x, h1, h2⟩ => ⟨x, h2, h1⟩).trans
        (hvert_lt w₂ w₁ hgt)

private def Ctx.HasCollision (c : Ctx) (f : c.Hist (c.d + 1)) : Prop :=
  ∃ p : c.H.PlusVert × c.H.PlusVert,
    p.1 ≠ p.2 ∧ ∃ x, c.embedVal f p.1 = some x ∧ c.embedVal f p.2 = some x

private lemma Ctx.exists_good_history (c : Ctx)
    (hbig : 4 * (c.hCard : ℝ) ^ 2 * c.atomConst ≤ c.scaleMin) :
    ∃ f : c.Hist (c.d + 1), 0 < c.histProb (c.d + 1) f ∧ ¬ c.AnyNone f ∧ ¬ c.HasCollision f := by
  classical
  have hB0 : 0 ≤ c.atomConst / c.scaleMin := div_nonneg c.atomConst_pos.le c.scaleMin_pos.le
  have hcoll : prob (c.histProb (c.d + 1)) c.HasCollision ≤ 1 / 4 := by
    calc
      prob (c.histProb (c.d + 1)) c.HasCollision
          ≤ ∑ p : c.H.PlusVert × c.H.PlusVert,
              prob (c.histProb (c.d + 1))
                (fun f => p.1 ≠ p.2 ∧ ∃ x, c.embedVal f p.1 = some x ∧ c.embedVal f p.2 = some x) :=
            prob_iUnion_le (c.histProb_isProbDist _).1 fun _ _ h => h
      _ ≤ ∑ _p : c.H.PlusVert × c.H.PlusVert, (c.atomConst / c.scaleMin) := by
            refine Finset.sum_le_sum fun p _ => ?_
            by_cases hne : p.1 ≠ p.2
            · exact (prob_mono (c.histProb_isProbDist _).1 fun _ h => h.2).trans
                (c.prob_pair_collision_le hne)
            · simp [prob, hne, hB0]
      _ = (c.hCard : ℝ) ^ 2 * (c.atomConst / c.scaleMin) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Ctx.hCard,
              nsmul_eq_mul, Nat.cast_mul, sq]
      _ ≤ 1 / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ c.scaleMin_pos (by norm_num)]
            linarith
  have hbad : prob (c.histProb (c.d + 1)) (fun f => c.AnyNone f ∨ c.HasCollision f) < 1 := by
    calc
      prob (c.histProb (c.d + 1)) (fun f => c.AnyNone f ∨ c.HasCollision f)
          ≤ prob (c.histProb (c.d + 1)) c.AnyNone + prob (c.histProb (c.d + 1)) c.HasCollision :=
            prob_le_of_le_add (c.histProb_isProbDist _).1 fun _ h => h
      _ < 1 / 4 + 1 / 4 := add_lt_add_of_lt_of_le c.prob_anyNone_lt hcoll
      _ < 1 := by norm_num
  by_contra hall
  push Not at hall
  have heq : prob (c.histProb (c.d + 1)) (fun f => c.AnyNone f ∨ c.HasCollision f) = 1 := by
    rw [← (c.histProb_isProbDist (c.d + 1)).2]
    unfold prob
    refine Finset.sum_congr rfl fun f _ => ?_
    split_ifs with hb
    · rfl
    · push Not at hb
      rcases eq_or_lt_of_le ((c.histProb_isProbDist _).1 f) with h0 | hp
      · exact h0
      · exact absurd (hall f hp hb.1) hb.2
  linarith

private lemma Ctx.exists_oriented_copy (c : Ctx)
    (hbig : 4 * (c.hCard : ℝ) ^ 2 * c.atomConst ≤ c.scaleMin) :
    ∃ φ : c.H.plusGraph.Copy (BipGraph.mk c.adj).toSimpleGraph,
      IsOrientedPlusCopy c.H (BipGraph.mk c.adj) φ := by
  classical
  obtain ⟨f, hfpos, hnoNone, hnoColl⟩ := c.exists_good_history hbig
  have htrunc_fst : ∀ {k : ℕ} (hk : k + 1 ≤ c.d + 1),
      (c.truncHist hk f).1 = c.truncHist (by omega : k ≤ c.d + 1) f := by
    intro k hk
    have := c.truncHist_succ (le_refl k) (c.truncHist hk f).1 (c.truncHist hk f).2
    rw [c.truncHist_refl, Prod.mk.eta, c.truncHist_trans] at this
    exact this.symm
  have hanc_pos : ∀ {k : ℕ} (hk : k < c.d + 1),
      0 < c.anchorLaw k (c.truncHist (le_of_lt hk) f) (c.getAnchor hk f) := by
    intro k hk
    have hp := c.histProb_trunc_pos hk hfpos
    rw [← htrunc_fst hk]
    set tr : c.Hist (k + 1) := c.truncHist hk f
    rcases eq_or_lt_of_le ((c.anchorLaw_isProbDist k tr.1).1 tr.2.1) with h0 | hpos
    · have : c.histProb (k + 1) tr = 0 := by
        change c.histProb k tr.1 * c.anchorLaw k tr.1 tr.2.1 * c.vecLaw k tr.1 tr.2.1 tr.2.2 = 0
        rw [← h0, mul_zero, zero_mul]
      linarith
    · exact hpos
  have hx_pos : ∀ {k : ℕ} (hk : k < c.d + 1) (w : LVert c.H k),
      0 < c.xLaw k (c.truncHist (le_of_lt hk) f) (c.getAnchor hk f) w (c.getVec hk f w) := by
    intro k hk w
    have hp := c.histProb_trunc_pos hk hfpos
    have hvp : 0 < c.vecLaw k (c.truncHist hk f).1 (c.truncHist hk f).2.1 (c.truncHist hk f).2.2 := by
      rcases eq_or_lt_of_le ((c.vecLaw_isProbDist k _ _).1 _) with h0 | hpos
      · have : c.histProb (k + 1) (c.truncHist hk f) = 0 := by
          change c.histProb k _ * c.anchorLaw k _ _ * c.vecLaw k _ _ _ = 0
          rw [← h0, mul_zero]
        linarith
      · exact hpos
    rw [← htrunc_fst hk]
    rcases eq_or_lt_of_le ((c.xLaw_isProbDist k _ _ w).1 _) with h0 | hpos
    · have : c.vecLaw k (c.truncHist hk f).1 (c.truncHist hk f).2.1 (c.truncHist hk f).2.2 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ w) h0.symm
      linarith
    · exact hpos
  have hval_isSome : ∀ u : c.H.PlusVert, (c.embedVal f u).isSome := by
    rintro (k | ⟨i, w⟩)
    · simp [Ctx.embedVal]
    · cases h : c.getVec i.isLt f (c.toLVert i w) with
      | none => exact absurd ⟨i, c.toLVert i w, h⟩ hnoNone
      | some _ => simp [Ctx.embedVal, h]
  let φfun : c.H.PlusVert → Fin c.A ⊕ Fin c.B := fun u => (c.embedVal f u).get (hval_isSome u)
  have hφ_eq : ∀ u, c.embedVal f u = some (φfun u) := fun u => (Option.some_get _).symm
  have hget_vert : ∀ (i : Fin (c.d + 1)) (w : Fin (c.H.sz i)),
      ∃ x : Fin (c.partSz i.val),
        c.getVec i.isLt f (c.toLVert i w) = some x ∧ φfun (Sum.inr ⟨i, w⟩) = c.toHost i.val x := by
    intro i w
    have hv := hφ_eq (Sum.inr ⟨i, w⟩)
    simp only [Ctx.embedVal] at hv
    cases h : c.getVec i.isLt f (c.toLVert i w) with
    | none => simp [h] at hv
    | some x =>
        simp only [h, Option.map_some, Option.some.injEq] at hv
        exact ⟨x, rfl, hv.symm⟩
  have hanc_consec : ∀ {k₁ k₂ : Fin c.d}, k₁.val + 1 = k₂.val →
      (BipGraph.mk c.adj).toSimpleGraph.Adj (φfun (Sum.inl k₁)) (φfun (Sum.inl k₂)) := by
    intro k₁ k₂ hstep
    have hadj : c.layerAdj (k₁.val + 1)
        (c.getAnchor (Nat.lt_succ_of_lt k₁.isLt) f)
        (c.getAnchor (Nat.lt_succ_of_lt (show k₁.val + 1 < c.d by omega)) f) := by
      have hp' := hanc_pos (show k₁.val + 1 < c.d + 1 by omega)
      change 0 < c.unifNbr (k₁.val + 1) (c.getAnchor (Nat.lt_succ_of_lt k₁.isLt) f) _ at hp'
      unfold Ctx.unifNbr at hp'
      split_ifs at hp' with ha
      · exact ha
      · linarith
    have heq₁ : φfun (Sum.inl k₁) = c.toHost (k₁.val + 1) (c.getAnchor (Nat.lt_succ_of_lt k₁.isLt) f) := by
      exact Option.some.inj (hφ_eq (Sum.inl k₁)).symm
    have heq₂ : φfun (Sum.inl k₂) =
        c.toHost (k₁.val + 2) (c.getAnchor (Nat.lt_succ_of_lt (show k₁.val + 1 < c.d by omega)) f) := by
      have hk2_eq : k₂ = ⟨k₁.val + 1, by omega⟩ := Fin.ext hstep.symm
      conv_lhs => rw [hk2_eq]
      exact Option.some.inj (hφ_eq (Sum.inl ⟨k₁.val + 1, by omega⟩)).symm
    rw [heq₁, heq₂]
    exact hadj
  have hanc_vert_adj : ∀ (k : Fin c.d) (v : c.H.Vert),
      k.succ.val + 1 = v.1.val ∨ v.1.val + 1 = k.succ.val →
      (BipGraph.mk c.adj).toSimpleGraph.Adj (φfun (Sum.inl k)) (φfun (Sum.inr v)) := by
    rintro k ⟨i, w⟩ (hup | hdn)
    · have hi_eq : i.val = k.val + 2 := by simp at hup; omega
      obtain ⟨x, hxv, hφv⟩ := hget_vert i w
      have hxp := hx_pos i.isLt (c.toLVert i w)
      rw [hxv] at hxp
      have href_pos : 0 < c.refLaw i.val (c.truncHist (le_of_lt i.isLt) f) (c.toLVert i w) x := by
        unfold Ctx.xLaw Ctx.mkXLaw at hxp
        split_ifs at hxp
        · exact (condDist_some_pos hxp).2
        · exact (condDist_some_pos hxp).2
      have hk2 : k.val + 2 < c.d + 1 := by omega
      have hi_fin : i = ⟨k.val + 2, hk2⟩ := Fin.ext hi_eq
      subst hi_fin
      set g : c.Hist (k.val + 2) := c.truncHist (le_of_lt hk2) f with hg_def
      have href_g : 0 < c.refLaw (k.val + 2) (g.1, (g.2.1, g.2.2))
          (c.toLVert ⟨k.val + 2, hk2⟩ w) x := href_pos
      obtain ⟨t, _, hval, hreq⟩ := c.refLaw_succ_pos href_g
      rw [hreq] at href_g
      unfold Ctx.nextRef at href_g
      rw [ite_eq_left hval] at href_g
      have hap : 0 < c.anchorLaw (k.val + 1) g.1 x := by
        rcases eq_or_lt_of_le ((c.anchorLaw_isProbDist _ _).1 x) with h0 | hp
        · rw [← h0, zero_mul, zero_div] at href_g; linarith
        · exact hp
      rw [hg_def, htrunc_fst (le_of_lt hk2)] at hap
      change 0 < c.unifNbr (k.val + 1) (c.getAnchor (Nat.lt_succ_of_lt k.isLt) f) x at hap
      unfold Ctx.unifNbr at hap
      have hadj : c.layerAdj (k.val + 1) (c.getAnchor (Nat.lt_succ_of_lt k.isLt) f) x := by
        split_ifs at hap with ha
        · exact ha
        · linarith
      have heq₁ : φfun (Sum.inl k) =
          c.toHost (k.val + 1) (c.getAnchor (Nat.lt_succ_of_lt k.isLt) f) :=
        Option.some.inj (hφ_eq (Sum.inl k)).symm
      rw [heq₁, hφv]
      exact hadj
    · have hi_eq : i.val = k.val := by simp at hdn; omega
      have hi_fin : i = k.castSucc := Fin.ext hi_eq
      subst hi_fin
      obtain ⟨x, hxv, hφv⟩ := hget_vert k.castSucc w
      have hxp := hx_pos k.castSucc.isLt (c.toLVert k.castSucc w)
      rw [hxv] at hxp
      unfold Ctx.xLaw Ctx.mkXLaw at hxp
      simp only [Fin.val_castSucc, k.isLt, ↓reduceIte] at hxp
      have hadj : c.layerAdj k.val x (c.getAnchor k.castSucc.isLt f) :=
        (condDist_some_pos hxp).1
      have heq₁ : φfun (Sum.inl k) =
          c.toHost (k.val + 1) (c.getAnchor (Nat.lt_succ_of_lt k.isLt) f) :=
        Option.some.inj (hφ_eq (Sum.inl k)).symm
      rw [heq₁, hφv]
      exact (BipGraph.mk c.adj).toSimpleGraph.symm.symm _ _ hadj
  have hvert_edge : ∀ (k : Fin c.d) (v : Fin (c.H.sz k.castSucc)) (w : Fin (c.H.sz k.succ)),
      v ∈ c.H.parents k w →
      (BipGraph.mk c.adj).toSimpleGraph.Adj
        (φfun (Sum.inr ⟨k.castSucc, v⟩)) (φfun (Sum.inr ⟨k.succ, w⟩)) := by
    intro k v w hmem
    obtain ⟨y, hyv, hφv⟩ := hget_vert k.castSucc v
    obtain ⟨x, hxw, hφw⟩ := hget_vert k.succ w
    have hxp := hx_pos k.succ.isLt (c.toLVert k.succ w)
    rw [hxw] at hxp
    have href_pos : 0 < c.refLaw (k.val + 1)
        (c.truncHist (le_of_lt k.succ.isLt) f) (c.toLVert k.succ w) x := by
      unfold Ctx.xLaw Ctx.mkXLaw at hxp
      split_ifs at hxp
      · exact (condDist_some_pos hxp).2
      · exact (condDist_some_pos hxp).2
    set g : c.Hist (k.val + 1) := c.truncHist (le_of_lt k.succ.isLt) f with hg_def
    have href_g : 0 < c.refLaw (k.val + 1) (g.1, (g.2.1, g.2.2))
        (c.toLVert k.succ w) x := href_pos
    obtain ⟨t, hmt, hval, hreq⟩ := c.refLaw_succ_pos href_g
    rw [hreq] at href_g
    unfold Ctx.nextRef at href_g
    rw [ite_eq_left hval] at href_g
    have hpp : 0 < c.parentProd k.val g.1 (c.toLVert k.succ w) x t := by
      rcases eq_or_lt_of_le (c.parentProd_nonneg k.val _ _ x t) with h0 | hp
      · rw [← h0, mul_zero, zero_div] at href_g; linarith
      · exact hp
    have hvmem : c.toLVert k.castSucc v ∈ lparents c.H k.val (c.toLVert k.succ w) := by
      simp only [lparents, k.isLt, ↓reduceDIte, Finset.mem_map]
      exact ⟨v, hmem, Fin.ext rfl⟩
    let vs : lparents c.H k.val (c.toLVert k.succ w) := ⟨c.toLVert k.castSucc v, hvmem⟩
    have htv : t vs = y := by
      have hm := hmt vs
      have hfst : g.2.2 = c.getVec k.castSucc.isLt f := by rw [hg_def]; rfl
      rw [hfst, hyv] at hm
      exact Option.some.inj hm.symm
    have hxlp : 0 < c.xLaw k.val g.1 x vs.1 (some y) := by
      rw [← htv]
      rcases eq_or_lt_of_le ((c.xLaw_isProbDist k.val _ x vs.1).1 (some (t vs))) with h0 | hp
      · have : c.parentProd k.val g.1 (c.toLVert k.succ w) x t = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ vs) h0.symm
        linarith
      · exact hp
    unfold Ctx.xLaw Ctx.mkXLaw at hxlp
    rw [ite_eq_left k.isLt] at hxlp
    have hadj : c.layerAdj k.val y x := (condDist_some_pos hxlp).1
    rw [hφv, hφw]
    exact hadj
  refine ⟨⟨⟨φfun, ?_⟩, ?_⟩, ?_⟩
  · intro u₁ u₂ hadj
    rcases u₁ with k₁ | ⟨i₁, w₁⟩ <;> rcases u₂ with k₂ | ⟨i₂, w₂⟩
    · rcases hadj with h1 | h2
      · simp only [LayeredGraph.plusLayer, Fin.val_succ] at h1
        exact hanc_consec (by omega)
      · simp only [LayeredGraph.plusLayer, Fin.val_succ] at h2
        exact (BipGraph.mk c.adj).toSimpleGraph.symm.symm _ _ (hanc_consec (by omega))
    · exact hanc_vert_adj k₁ ⟨i₂, w₂⟩ hadj
    · exact (BipGraph.mk c.adj).toSimpleGraph.symm.symm _ _ (hanc_vert_adj k₂ ⟨i₁, w₁⟩ hadj)
    · rcases hadj with ⟨k, hi1, hi2, hmem⟩ | ⟨k, hi1, hi2, hmem⟩
      · subst hi1; subst hi2
        exact hvert_edge k w₁ w₂ hmem
      · subst hi1; subst hi2
        exact (BipGraph.mk c.adj).toSimpleGraph.symm.symm _ _ (hvert_edge k w₂ w₁ hmem)
  · intro u₁ u₂ heq
    change φfun u₁ = φfun u₂ at heq
    by_contra hne
    exact hnoColl ⟨(u₁, u₂), hne, φfun u₁, hφ_eq u₁, by
      dsimp only; rw [heq]; exact hφ_eq u₂⟩
  · rintro (k | ⟨i, w⟩)
    · have heq : φfun (Sum.inl k) =
          c.toHost (k.val + 1) (c.getAnchor (Nat.lt_succ_of_lt k.isLt) f) :=
        Option.some.inj (hφ_eq (Sum.inl k)).symm
      change if (k.val + 1) % 2 = 0 then (∃ a, φfun (Sum.inl k) = Sum.inl a) else
        (∃ b, φfun (Sum.inl k) = Sum.inr b)
      rw [heq, Ctx.toHost]
      split_ifs <;> exact ⟨_, rfl⟩
    · obtain ⟨x, _, hφv⟩ := hget_vert i w
      change if i.val % 2 = 0 then (∃ a, φfun (Sum.inr ⟨i, w⟩) = Sum.inl a) else
        (∃ b, φfun (Sum.inr ⟨i, w⟩) = Sum.inr b)
      rw [hφv, Ctx.toHost]
      split_ifs <;> exact ⟨_, rfl⟩

/-! ### Main exported theorems -/

private lemma two_le_evenAdjMax {d : ℕ} (hd : 2 ≤ d) {rb : Fin d → ℕ} (hrb : ∀ i, 1 ≤ rb i) :
    2 ≤ evenAdjMax rb := by
  let i2 : Fin (d + 1) := ⟨2, by omega⟩
  have hmem : i2 ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val % 2 = 0) := by
    simp [i2]
  have hge : 2 ≤ adjBound rb i2 := by
    unfold adjBound
    have h1 := hrb ⟨1, by omega⟩
    simp only [i2, show 0 < 2 by omega, ↓reduceDIte, show (2 : ℕ) - 1 = 1 from rfl,
      le_refl, ↓reduceIte]
    omega
  exact hge.trans (Finset.le_sup (f := adjBound rb) hmem)

private lemma two_le_oddAdjMax {d : ℕ} (hd : 2 ≤ d) {rb : Fin d → ℕ} (hrb : ∀ i, 1 ≤ rb i) :
    2 ≤ oddAdjMax rb := by
  let i1 : Fin (d + 1) := ⟨1, by omega⟩
  have hmem : i1 ∈ Finset.univ.filter (fun i : Fin (d + 1) => i.val % 2 = 1) := by
    simp [i1]
  have hge : 2 ≤ adjBound rb i1 := by
    unfold adjBound
    have h0 := hrb ⟨0, by omega⟩
    have hlt : 1 < d := by omega
    simp only [i1, show 0 < 1 by omega, ↓reduceDIte, show (1 : ℕ) - 1 = 0 from rfl,
      show ¬ (2 ≤ 1) by omega, ↓reduceIte, hlt]
    omega
  exact hge.trans (Finset.le_sup (f := adjBound rb) hmem)

private lemma edge_bound_of_apow_lt {e a b K : ℝ} {u : ℕ} (hu : 2 ≤ u)
    (ha0 : 0 < a) (hb0 : 0 < b) (hK1 : 1 ≤ K)
    (h : a * (e / (a * b)) ^ u ≤ 2 ^ u * K) :
    e ≤ (2 * K) * b * a ^ (1 - 1 / (u : ℝ)) := by
  have hu0 : u ≠ 0 := by omega
  have hur : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  refine le_of_pow_le_pow_left₀ hu0 (by positivity) ?_
  have hrpow : (a ^ (1 - 1 / (u : ℝ))) ^ u = a ^ (u - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
    have hexp : (1 - 1 / (u : ℝ)) * (u : ℝ) = ((u - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have : (u : ℝ) ≠ 0 := hur.ne'
      field_simp
    rw [hexp, Real.rpow_natCast]
  rw [mul_pow, mul_pow, hrpow, mul_pow]
  have hKu : K ≤ K ^ u := le_self_pow₀ hK1 hu0
  have hlhs : e ^ u = (a * (e / (a * b)) ^ u) * (b ^ u * a ^ (u - 1)) := by
    rw [div_pow, mul_pow]
    have ha_split : a * a ^ (u - 1) = a ^ u := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hau : a ^ u ≠ 0 := pow_ne_zero u ha0.ne'
    have hbu : b ^ u ≠ 0 := pow_ne_zero u hb0.ne'
    field_simp
    rw [mul_assoc, ha_split]
  rw [hlhs]
  calc
    (a * (e / (a * b)) ^ u) * (b ^ u * a ^ (u - 1))
        ≤ (2 ^ u * K) * (b ^ u * a ^ (u - 1)) :=
          mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ (2 ^ u * K ^ u) * (b ^ u * a ^ (u - 1)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKu (by positivity)) (by positivity)
    _ = 2 ^ u * K ^ u * b ^ u * a ^ (u - 1) := by ring

/-- Theorem 3 (`(A4)`): rectangular upper bound forbidding an oriented copy of `H^+`. -/
theorem theorem_rect {d : ℕ} (hd : 2 ≤ d) (rb : Fin d → ℕ) (hrb : ∀ i, 1 ≤ rb i)
    (H : LayeredGraph d) (hH : H.HasParentBounds rb) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℕ) (G : BipGraph (Fin a) (Fin b)),
      (¬ ∃ φ : H.plusGraph.Copy G.toSimpleGraph, IsOrientedPlusCopy H G φ) →
      (G.edgeCount : ℝ) ≤
        C * ((b : ℝ) * (a : ℝ) ^ (1 - 1 / (evenAdjMax rb : ℝ)) +
             (a : ℝ) * (b : ℝ) ^ (1 - 1 / (oddAdjMax rb : ℝ))) := by
  classical
  set h : ℕ := Fintype.card H.PlusVert
  set R : ℕ := Finset.univ.sup rb
  set η : ℝ := (9 * ((h : ℝ) + 1))⁻¹
  set K : ℝ := max 1 (4 * (h : ℝ) ^ 2 * η⁻¹ ^ (R + 2))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hC0 : 0 < 2 * K := by linarith
  refine ⟨2 * K, hC0, fun a b G hfree => ?_⟩
  by_cases he0 : G.edgeCount = 0
  · rw [he0, Nat.cast_zero]
    positivity
  have he1 : 1 ≤ G.edgeCount := Nat.pos_of_ne_zero he0
  have hu2 : 2 ≤ evenAdjMax rb := two_le_evenAdjMax hd hrb
  have hv2 : 2 ≤ oddAdjMax rb := two_le_oddAdjMax hd hrb
  obtain ⟨S₁, S₂, hS₁, hS₂, hρ0, hρ1, hu_ineq, hv_ineq, hdeg₁, hdeg₂⟩ :=
    minDeg_reduction hu2 hv2 G he1
  set A : ℕ := S₁.card
  set B : ℕ := S₂.card
  have hA1 : 1 ≤ A := Finset.one_le_card.mpr hS₁
  have hB1 : 1 ≤ B := Finset.one_le_card.mpr hS₂
  have ha1 : 1 ≤ a := hA1.trans ((Finset.card_le_univ S₁).trans_eq (Fintype.card_fin a))
  have hb1 : 1 ≤ b := hB1.trans ((Finset.card_le_univ S₂).trans_eq (Fintype.card_fin b))
  have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  set ρ : ℝ := (subEdges G S₁ S₂ : ℝ) / ((A : ℝ) * (B : ℝ))
  set q : ℝ := ρ / 2
  have hq0 : 0 < q := half_pos hρ0
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith
  have hnot_both : ¬ (K ≤ (A : ℝ) * q ^ evenAdjMax rb ∧ K ≤ (B : ℝ) * q ^ oddAdjMax rb) := by
    rintro ⟨hKA, hKB⟩
    let e₁ : Fin A ≃ { x : Fin a // x ∈ S₁ } := S₁.equivFin.symm
    let e₂ : Fin B ≃ { y : Fin b // y ∈ S₂ } := S₂.equivFin.symm
    let adjSub : Fin A → Fin B → Prop := fun x y => G.adj (e₁ x).1 (e₂ y).1
    have hd1 : ∀ x : Fin A, q * (B : ℝ) ≤
        ((Finset.univ.filter fun y : Fin B => adjSub x y).card : ℝ) := by
      intro x
      have hc : (Finset.univ.filter fun y : Fin B => adjSub x y).card =
          (S₂.filter fun y => G.adj (e₁ x).1 y).card := by
        refine Finset.card_bij (fun y _ => (e₂ y).1) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjSub] at hy ⊢
          exact ⟨(e₂ y).2, hy⟩
        · intro y₁ _ y₂ _ heq
          exact e₂.injective (Subtype.ext heq)
        · intro y hy
          simp only [Finset.mem_filter] at hy
          refine ⟨e₂.symm ⟨y, hy.1⟩, ?_, by simp⟩
          simp [adjSub, hy.2]
      rw [hc]
      exact hdeg₁ (e₁ x).1 (e₁ x).2
    have hd2 : ∀ y : Fin B, q * (A : ℝ) ≤
        ((Finset.univ.filter fun x : Fin A => adjSub x y).card : ℝ) := by
      intro y
      have hc : (Finset.univ.filter fun x : Fin A => adjSub x y).card =
          (S₁.filter fun x => G.adj x (e₂ y).1).card := by
        refine Finset.card_bij (fun x _ => (e₁ x).1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjSub] at hx ⊢
          exact ⟨(e₁ x).2, hx⟩
        · intro x₁ _ x₂ _ heq
          exact e₁.injective (Subtype.ext heq)
        · intro x hx
          simp only [Finset.mem_filter] at hx
          refine ⟨e₁.symm ⟨x, hx.1⟩, ?_, by simp⟩
          simp [adjSub, hx.2]
      rw [hc]
      exact hdeg₂ (e₂ y).1 (e₂ y).2
    let ctx : Ctx :=
      { d := d, hd := hd, rb := rb, hrb := hrb, H := H, hH := hH,
        A := A, B := B, hA := hA1, hB := hB1, adj := adjSub,
        q := q, hq := hq0, hq1 := hq1, hdeg₁ := hd1, hdeg₂ := hd2 }
    have hbig : 4 * (ctx.hCard : ℝ) ^ 2 * ctx.atomConst ≤ ctx.scaleMin :=
      (le_max_right _ _).trans (le_min hKA hKB)
    obtain ⟨φ, hori⟩ := ctx.exists_oriented_copy hbig
    let lift : Fin A ⊕ Fin B → Fin a ⊕ Fin b := Sum.map (fun x => (e₁ x).1) (fun y => (e₂ y).1)
    have hlift_inj : Function.Injective lift :=
      (Subtype.val_injective.comp e₁.injective).sumMap (Subtype.val_injective.comp e₂.injective)
    refine hfree ⟨⟨⟨fun u => lift (φ u), ?_⟩, hlift_inj.comp φ.injective⟩, ?_⟩
    · intro u₁ u₂ hadj
      have h : (BipGraph.mk ctx.adj).toSimpleGraph.Adj (φ u₁) (φ u₂) := φ.1.map_rel' hadj
      cases h1 : φ u₁ <;> cases h2 : φ u₂ <;>
        rw [h1, h2] at h <;>
        simp only [lift, Sum.map_inl, Sum.map_inr, BipGraph.toSimpleGraph] at h ⊢
      · exact h
      · exact h
    · intro u
      have h := hori u
      split_ifs at h ⊢
      · obtain ⟨x, hx⟩ := h; exact ⟨(e₁ x).1, by simp [lift, hx]⟩
      · obtain ⟨y, hy⟩ := h; exact ⟨(e₂ y).1, by simp [lift, hy]⟩
  have hρ_eq : ρ = 2 * q := by dsimp only [q]; ring
  have hterm1_nn : 0 ≤ (b : ℝ) * (a : ℝ) ^ (1 - 1 / (evenAdjMax rb : ℝ)) := by positivity
  have hterm2_nn : 0 ≤ (a : ℝ) * (b : ℝ) ^ (1 - 1 / (oddAdjMax rb : ℝ)) := by positivity
  by_cases hKA : K ≤ (A : ℝ) * q ^ evenAdjMax rb
  · have hKB : (B : ℝ) * q ^ oddAdjMax rb < K := lt_of_not_ge fun h => hnot_both ⟨hKA, h⟩
    have hbp : (b : ℝ) * ((G.edgeCount : ℝ) / ((b : ℝ) * (a : ℝ))) ^ oddAdjMax rb ≤
        2 ^ oddAdjMax rb * K := by
      rw [mul_comm (b : ℝ) (a : ℝ)]
      calc
        (b : ℝ) * ((G.edgeCount : ℝ) / ((a : ℝ) * (b : ℝ))) ^ oddAdjMax rb
            ≤ (B : ℝ) * (2 * q) ^ oddAdjMax rb := by rwa [← hρ_eq]
        _ = 2 ^ oddAdjMax rb * ((B : ℝ) * q ^ oddAdjMax rb) := by rw [mul_pow]; ring
        _ ≤ 2 ^ oddAdjMax rb * K := mul_le_mul_of_nonneg_left hKB.le (by positivity)
    have hbnd := edge_bound_of_apow_lt hv2 hb0 ha0 hK1 hbp
    nlinarith
  · have hKAlt : (A : ℝ) * q ^ evenAdjMax rb < K := lt_of_not_ge hKA
    have hap : (a : ℝ) * ((G.edgeCount : ℝ) / ((a : ℝ) * (b : ℝ))) ^ evenAdjMax rb ≤
        2 ^ evenAdjMax rb * K := by
      calc
        (a : ℝ) * ((G.edgeCount : ℝ) / ((a : ℝ) * (b : ℝ))) ^ evenAdjMax rb
            ≤ (A : ℝ) * (2 * q) ^ evenAdjMax rb := by rwa [← hρ_eq]
        _ = 2 ^ evenAdjMax rb * ((A : ℝ) * q ^ evenAdjMax rb) := by rw [mul_pow]; ring
        _ ≤ 2 ^ evenAdjMax rb * K := mul_le_mul_of_nonneg_left hKAlt.le (by positivity)
    have hbnd := edge_bound_of_apow_lt hu2 ha0 hb0 hK1 hap
    nlinarith

/-- Rectangular upper bound directly for an oriented copy of `H` itself (restricting
    `theorem_rect` from `H^+` to the original vertices `Sum.inr`). -/
theorem theorem_rect_orig {d : ℕ} (hd : 2 ≤ d) (rb : Fin d → ℕ) (hrb : ∀ i, 1 ≤ rb i)
    (H : LayeredGraph d) (hH : H.HasParentBounds rb) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℕ) (G : BipGraph (Fin a) (Fin b)),
      (¬ ∃ φ : H.toSimpleGraph.Copy G.toSimpleGraph,
        ∀ v : H.Vert,
          if v.1.val % 2 = 0 then (∃ x, φ v = Sum.inl x) else (∃ y, φ v = Sum.inr y)) →
      (G.edgeCount : ℝ) ≤
        C * ((b : ℝ) * (a : ℝ) ^ (1 - 1 / (evenAdjMax rb : ℝ)) +
             (a : ℝ) * (b : ℝ) ^ (1 - 1 / (oddAdjMax rb : ℝ))) := by
  obtain ⟨C, hC, hrect⟩ := theorem_rect hd rb hrb H hH
  refine ⟨C, hC, fun a b G hfree => hrect a b G ?_⟩
  rintro ⟨φ, hori⟩
  exact hfree ⟨⟨⟨fun v => φ (Sum.inr v), fun hadj => φ.1.map_rel' hadj⟩,
    φ.injective.comp Sum.inr_injective⟩, fun v => hori (Sum.inr v)⟩

private lemma extremalNumber_bound_of_rect {d r m : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (H : LayeredGraph d) (hH : H.InClass r)
    (heven : evenAdjMax (fun _ : Fin d => r) ≤ m)
    (hodd : oddAdjMax (fun _ : Fin d => r) ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H.toSimpleGraph : ℝ) ≤
      C * (n : ℝ) ^ (2 - 1 / (m : ℝ)) := by
  classical
  let rb : Fin d → ℕ := fun _ => r
  have hrb : ∀ i : Fin d, 1 ≤ rb i := fun _ => hr
  have hu2 : 2 ≤ evenAdjMax rb := two_le_evenAdjMax hd hrb
  have hv2 : 2 ≤ oddAdjMax rb := two_le_oddAdjMax hd hrb
  obtain ⟨C₀, hC₀, hrect⟩ := theorem_rect_orig hd rb hrb H hH
  refine ⟨4 * C₀, by linarith, fun n => ?_⟩
  set S : Set ℕ := { k : ℕ | ∃ G : SimpleGraph (Fin n),
    IsHFree H.toSimpleGraph G ∧ G.edgeSet.ncard = k }
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := by
      refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
      rintro k ⟨G, _, rfl⟩
      rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
      exact Finset.card_le_univ _
    obtain ⟨G, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
    change ((sSup S : ℕ) : ℝ) ≤ _
    rw [← hcard]
    by_cases hn0 : n = 0
    · subst hn0
      have hempty : G.edgeSet = ∅ := by
        ext e; induction e using Sym2.ind with | _ u _ => exact u.elim0
      rw [hempty, Set.ncard_empty, Nat.cast_zero]
      positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    obtain ⟨G', hG'le, ⟨col, hcol⟩, hcut⟩ := max_cut_bipartite G
    let S₁ : Finset (Fin n) := Finset.univ.filter fun x => col x = false
    let S₂ : Finset (Fin n) := Finset.univ.filter fun x => col x = true
    let a : ℕ := S₁.card
    let b : ℕ := S₂.card
    let e₁ : Fin a ≃ { x : Fin n // x ∈ S₁ } := S₁.equivFin.symm
    let e₂ : Fin b ≃ { y : Fin n // y ∈ S₂ } := S₂.equivFin.symm
    let Gb : BipGraph (Fin a) (Fin b) := ⟨fun x y => G'.Adj (e₁ x).1 (e₂ y).1⟩
    have ha_le : (a : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S₁).trans_eq (Fintype.card_fin n)
    have hb_le : (b : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S₂).trans_eq (Fintype.card_fin n)
    have hGb_free : ¬ ∃ φ : H.toSimpleGraph.Copy Gb.toSimpleGraph,
        ∀ v : H.Vert,
          if v.1.val % 2 = 0 then (∃ x, φ v = Sum.inl x) else (∃ y, φ v = Sum.inr y) := by
      rintro ⟨φ, _⟩
      let emb : Fin a ⊕ Fin b → Fin n := Sum.elim (fun x => (e₁ x).1) (fun y => (e₂ y).1)
      have hemb_inj : Function.Injective emb := by
        rintro (x₁ | y₁) (x₂ | y₂) heq
        · exact congrArg Sum.inl (e₁.injective (Subtype.ext heq))
        · exfalso
          have hx : col (e₁ x₁).1 = false := (Finset.mem_filter.mp (e₁ x₁).2).2
          have hy : col (e₂ y₂).1 = true := (Finset.mem_filter.mp (e₂ y₂).2).2
          simp only [emb, Sum.elim_inl, Sum.elim_inr] at heq
          rw [heq] at hx
          exact Bool.false_ne_true (hx.symm.trans hy)
        · exfalso
          have hy : col (e₂ y₁).1 = true := (Finset.mem_filter.mp (e₂ y₁).2).2
          have hx : col (e₁ x₂).1 = false := (Finset.mem_filter.mp (e₁ x₂).2).2
          simp only [emb, Sum.elim_inr, Sum.elim_inl] at heq
          rw [heq] at hy
          exact Bool.false_ne_true (hx.symm.trans hy)
        · exact congrArg Sum.inr (e₂.injective (Subtype.ext heq))
      have hcopy : H.toSimpleGraph.Copy G :=
        ⟨⟨fun v => emb (φ v), @fun v₁ v₂ hadj => by
          have h : Gb.toSimpleGraph.Adj (φ v₁) (φ v₂) := φ.1.map_rel' hadj
          cases h1 : φ v₁ <;> cases h2 : φ v₂ <;>
            rw [h1, h2] at h <;>
            simp only [emb, Sum.elim_inl, Sum.elim_inr, Gb, BipGraph.toSimpleGraph] at h ⊢
          · exact hG'le h
          · exact hG'le (G'.symm.symm _ _ h)⟩, hemb_inj.comp φ.injective⟩
      exact hfree.false hcopy
    have hedge_le : G'.edgeSet.ncard ≤ Gb.edgeCount := by
      unfold BipGraph.edgeCount
      let E := { p : Fin a × Fin b | Gb.adj p.1 p.2 }
      let f : Fin a × Fin b → Sym2 (Fin n) := fun p => s((e₁ p.1).1, (e₂ p.2).1)
      have hsub : G'.edgeSet ⊆ f '' E := by
        intro e he
        induction e using Sym2.ind with
        | _ x y =>
            simp only [SimpleGraph.mem_edgeSet] at he
            have hne := hcol x y he
            cases hcx : col x <;> cases hcy : col y
            · exact absurd (hcx.trans hcy.symm) hne
            · refine ⟨(e₁.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩⟩,
                e₂.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩⟩), ?_, ?_⟩
              · change G'.Adj (e₁ (e₁.symm _)).1 (e₂ (e₂.symm _)).1
                rw [e₁.apply_symm_apply, e₂.apply_symm_apply]
                exact he
              · dsimp only [f]
                rw [e₁.apply_symm_apply, e₂.apply_symm_apply]
            · refine ⟨(e₁.symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy⟩⟩,
                e₂.symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx⟩⟩), ?_, ?_⟩
              · change G'.Adj (e₁ (e₁.symm _)).1 (e₂ (e₂.symm _)).1
                rw [e₁.apply_symm_apply, e₂.apply_symm_apply]
                exact G'.symm.symm _ _ he
              · dsimp only [f]
                rw [e₁.apply_symm_apply, e₂.apply_symm_apply, Sym2.eq_swap]
            · exact absurd (hcx.trans hcy.symm) hne
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_image_le (Set.toFinite E))
    have hterm : ∀ (x y : ℝ) (k : ℕ), 0 ≤ x → x ≤ (n : ℝ) → 0 ≤ y → y ≤ (n : ℝ) →
        2 ≤ k → k ≤ m → y * x ^ (1 - 1 / (k : ℝ)) ≤ (n : ℝ) ^ (2 - 1 / (m : ℝ)) := by
      intro x y k hx0 hxn hy0 hyn hk2 hkm
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hkr : (0 : ℝ) < (k : ℝ) := by linarith
      have hkm_r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      have hexp0 : 0 ≤ 1 - 1 / (k : ℝ) := by
        rw [sub_nonneg, div_le_one hkr]; exact hk1
      have hexp_le : 1 - 1 / (k : ℝ) ≤ 1 - 1 / (m : ℝ) := by
        linarith [one_div_le_one_div_of_le hkr hkm_r]
      calc
        y * x ^ (1 - 1 / (k : ℝ))
            ≤ (n : ℝ) * (n : ℝ) ^ (1 - 1 / (k : ℝ)) :=
              mul_le_mul hyn (Real.rpow_le_rpow hx0 hxn hexp0) (by positivity) (by linarith)
        _ ≤ (n : ℝ) * (n : ℝ) ^ (1 - 1 / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hexp_le) (by linarith)
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 - 1 / (m : ℝ)) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (2 - 1 / (m : ℝ)) := by
              rw [← Real.rpow_add (by linarith)]; ring_nf
    have hGb_bnd := hrect a b Gb hGb_free
    have ht1 := hterm a b (evenAdjMax rb) (Nat.cast_nonneg _) ha_le (Nat.cast_nonneg _) hb_le hu2 heven
    have ht2 := hterm b a (oddAdjMax rb) (Nat.cast_nonneg _) hb_le (Nat.cast_nonneg _) ha_le hv2 hodd
    have hcut_r : (G.edgeSet.ncard : ℝ) ≤ 2 * (Gb.edgeCount : ℝ) := by
      exact_mod_cast hcut.trans (Nat.mul_le_mul_left 2 hedge_le)
    nlinarith
  · change ((sSup S : ℕ) : ℝ) ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
    positivity

/-- Theorem 1: Turán exponent upper bounds for `C_{r, 2}` and `C_{r, d}` (`d ≥ 3`). -/
theorem theorem_upper (r : ℕ) (hr : 2 ≤ r) :
    (∀ H : LayeredGraph 2, H.InClass r →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H.toSimpleGraph : ℝ) ≤
        C * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 1))) ∧
    (∀ (d : ℕ), 3 ≤ d → ∀ H : LayeredGraph d, H.InClass r →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (extremalNumber n H.toSimpleGraph : ℝ) ≤
        C * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 2))) := by
  have hr1 : 1 ≤ r := by omega
  refine ⟨?_, ?_⟩
  · intro H hH
    have hall : ∀ i : Fin 3, adjBound (fun _ : Fin 2 => r) i ≤ r + 1 := by
      intro i
      unfold adjBound
      dsimp only
      split_ifs <;> omega
    have h := extremalNumber_bound_of_rect (d := 2) (r := r) (m := r + 1)
      le_rfl hr1 H hH
      (Finset.sup_le fun i _ => hall i)
      (Finset.sup_le fun i _ => hall i)
    simpa [Nat.cast_add, Nat.cast_one] using h
  · intro d hd H hH
    have hall : ∀ i : Fin (d + 1), adjBound (fun _ : Fin d => r) i ≤ r + 2 := by
      intro i
      unfold adjBound
      dsimp only
      split_ifs <;> omega
    have h := extremalNumber_bound_of_rect (d := d) (r := r) (m := r + 2)
      (by omega) hr1 H hH
      (Finset.sup_le fun i _ => hall i)
      (Finset.sup_le fun i _ => hall i)
    simpa [Nat.cast_add, Nat.cast_ofNat] using h

end Layered
