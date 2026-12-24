import Layered.Defs
import Layered.Upper
import Layered.Binary
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Corollaries, subset towers, and sharpness/obstruction results (Sections 1, 3.5, 5)

Proves:
1. `three_layer_supremum`: `sup_{H ∈ C_{r, 2}(g)} liminf = sup limsup = 2 - 1 / (r + 1)`.
2. `doubleJoin`, `IsInD`, `doubleJoin_props`, `zarankiewicz_doubleJoin_upper`,
   and `corollary_rectangle` (Corollary 7, Section 3.5).
3. `subsetTower`, `subsetTower_sz`, `subsetTower_inClassExact`, `subsetTower_mono`,
   `embed_in_subsetTower`, `subset_towers`, and `subset_towers_high_depth` (Section 5.1).
4. `HasTreeBlockDecomp`, `subsetTower_two_inClass`, and `tower_obstruction` (Section 5.1).
5. `extremalNumber_mono_copy`, `sharp_with_anchors_k_st`, and
   `sharp_with_anchors_of_norm_graph` (Section 5).
6. `NonLayeredVert`, `nonLayeredGraph`, and `non_layered_two_degenerate` (Section 5).
-/

namespace Layered

open scoped BigOperators
open scoped Classical

/-! ### Shared helpers -/

private def copyComp {U V W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {G₃ : SimpleGraph W} (ψ : G₂.Copy G₃) (φ : G₁.Copy G₂) : G₁.Copy G₃ :=
  ⟨⟨fun u => ψ (φ u), fun h => ψ.toHom.map_rel' (φ.toHom.map_rel' h)⟩,
    ψ.injective.comp φ.injective⟩

private lemma isHFree_of_copy {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (h : Nonempty (H₁.Copy H₂)) (hf : IsHFree H₁ G) : IsHFree H₂ G := by
  obtain ⟨φ⟩ := h
  exact ⟨fun ψ => hf.false (copyComp ψ φ)⟩

private lemma extremalNumber_bddAbove (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    BddAbove { m : ℕ | ∃ G : SimpleGraph (Fin n), IsHFree H G ∧ G.edgeSet.ncard = m } := by
  refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
  rintro _ ⟨G, _, rfl⟩
  rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
  exact Finset.card_le_univ _

private lemma extremalNumber_le_sq (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    extremalNumber n H ≤ n * n := by
  unfold extremalNumber
  refine csSup_le' ?_
  rintro _ ⟨G, _, rfl⟩
  have h1 : G.edgeSet.ncard ≤ Fintype.card (Sym2 (Fin n)) := by
    rw [← SimpleGraph.coe_edgeFinset G, Set.ncard_coe_finset]
    exact Finset.card_le_univ _
  have h2 : Fintype.card (Sym2 (Fin n)) = (n + 1).choose 2 := by
    rw [Sym2.card, Fintype.card_fin]
  have h3 : (n + 1).choose 2 ≤ n * n := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have hmul : (n + 1) * n ≤ 2 * (n * n) := by nlinarith
    omega
  exact h1.trans (h2 ▸ h3)

/-- Monotonicity of `ex(n, H)` under non-induced subgraph containment. -/
theorem extremalNumber_mono_copy {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h : Nonempty (H₁.Copy H₂)) (n : ℕ) :
    extremalNumber n H₁ ≤ extremalNumber n H₂ := by
  unfold extremalNumber
  refine csSup_le' ?_
  rintro m ⟨G, hf, rfl⟩
  exact le_csSup (extremalNumber_bddAbove n H₂) ⟨G, isHFree_of_copy h hf, rfl⟩

private lemma zarankiewicz_bddAbove (a b : ℕ) {W : Type*} (F : SimpleGraph W) :
    BddAbove { m : ℕ | ∃ G : BipGraph (Fin a) (Fin b), IsHFree F G.toSimpleGraph ∧
      G.edgeCount = m } := by
  refine ⟨a * b, ?_⟩
  rintro _ ⟨G, _, rfl⟩
  unfold BipGraph.edgeCount
  calc { p : Fin a × Fin b | G.adj p.1 p.2 }.ncard
      ≤ Fintype.card (Fin a × Fin b) := by
        exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
          ((Set.ncard_univ _).trans Nat.card_eq_fintype_card)
    _ = a * b := by simp

private lemma zarankiewicz_le_mul (a b : ℕ) {W : Type*} (F : SimpleGraph W) :
    zarankiewicz a b F ≤ a * b :=
  csSup_le' fun _ ⟨G, _, hm⟩ => by
    subst hm
    unfold BipGraph.edgeCount
    calc { p : Fin a × Fin b | G.adj p.1 p.2 }.ncard
        ≤ Fintype.card (Fin a × Fin b) :=
          (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq
            ((Set.ncard_univ _).trans Nat.card_eq_fintype_card)
      _ = a * b := by simp

private lemma degeneracyEq_of_minDegGe {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} {r : ℕ} (hdeg : IsDegenerate G r) (hmin : MinDegGe G r) :
    DegeneracyEq G r := by
  refine ⟨hdeg, fun r' hr' h' => ?_⟩
  obtain ⟨v, _, hv⟩ := h' Finset.univ Finset.univ_nonempty
  simp only [Finset.coe_univ, Set.inter_univ] at hv
  exact absurd (hmin v) (by omega)

private lemma dite_of_pos {p : Prop} [d : Decidable p] {α : Sort*} {t : p → α} {e : ¬ p → α}
    (h : p) : dite p t e = t h := by
  cases d with
  | isFalse hf => exact absurd h hf
  | isTrue _ => rfl

private lemma sum_swap_inj {α β : Type*} :
    Function.Injective (Sum.swap : α ⊕ β → β ⊕ α) :=
  Function.LeftInverse.injective Sum.swap_swap

private lemma isCycle_four {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) :
    (SimpleGraph.Walk.cons hab (SimpleGraph.Walk.cons hbc
      (SimpleGraph.Walk.cons hcd (SimpleGraph.Walk.cons hda .nil)))).IsCycle := by
  have hab' : a ≠ b := G.ne_of_adj hab
  have hbc' : b ≠ c := G.ne_of_adj hbc
  have hcd' : c ≠ d := G.ne_of_adj hcd
  have hda' : d ≠ a := G.ne_of_adj hda
  refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩ <;> simp <;> tauto

private lemma isCycle_six {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (h4 : G.Adj d e) (h5 : G.Adj e f) (h6 : G.Adj f a)
    (hnd : [b, c, d, e, f, a].Nodup) :
    (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3
      (SimpleGraph.Walk.cons h4 (SimpleGraph.Walk.cons h5
        (SimpleGraph.Walk.cons h6 .nil)))))).IsCycle := by
  refine ⟨⟨⟨?_⟩, by simp⟩, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    simp [SimpleGraph.Walk.edges_cons]
    grind
  · simpa using hnd

private lemma logb_nat_nonneg {n m : ℕ} (hn : 2 ≤ n) : 0 ≤ Real.logb (n : ℝ) (m : ℝ) := by
  rcases m with _ | m
  · simp [Real.logb_zero]
  · exact Real.logb_nonneg (by exact_mod_cast (by omega : 1 < n))
      (by exact_mod_cast Nat.succ_pos m)

private lemma logb_nat_mono {n a b : ℕ} (hn : 2 ≤ n) (hab : a ≤ b) :
    Real.logb (n : ℝ) (a : ℝ) ≤ Real.logb (n : ℝ) (b : ℝ) := by
  rcases a with _ | a
  · simpa [Real.logb_zero] using logb_nat_nonneg (m := b) hn
  · exact Real.logb_le_logb_of_le (by exact_mod_cast (by omega : 1 < n))
      (by positivity) (by exact_mod_cast hab)

private lemma logb_nat_le_rpow {n m : ℕ} {B : ℝ} (hn : 2 ≤ n) (hB : 0 ≤ B)
    (hm : (m : ℝ) ≤ (n : ℝ) ^ B) : Real.logb (n : ℝ) (m : ℝ) ≤ B := by
  rcases m with _ | m
  · simpa [Real.logb_zero] using hB
  · have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [Real.logb_le_iff_le_rpow hn1 hpos]
    exact hm

private lemma tendsto_logb_const_zero (C : ℝ) :
    Filter.Tendsto (fun n : ℕ => Real.logb (n : ℝ) C) Filter.atTop (nhds 0) := by
  simp_rw [Real.logb]
  exact tendsto_const_nhds.div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma isBounded_of_bounds {g : ℕ → ℝ} {B : ℝ}
    (h : ∀ n : ℕ, 2 ≤ n → 0 ≤ g n ∧ g n ≤ B) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop g ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop g ∧
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop g := by
  have hge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop g :=
    ⟨0, Filter.eventually_atTop.mpr ⟨2, fun n hn => (h n hn).1⟩⟩
  have hle : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g :=
    ⟨B, Filter.eventually_atTop.mpr ⟨2, fun n hn => (h n hn).2⟩⟩
  exact ⟨hge, hle, hle.isCoboundedUnder_ge, hge.isCoboundedUnder_le⟩

private lemma limsup_logb_le_of_bound {f : ℕ → ℕ} {B C α : ℝ}
    (hB : ∀ n : ℕ, 2 ≤ n → 0 ≤ Real.logb (n : ℝ) (f n : ℝ) ∧
      Real.logb (n : ℝ) (f n : ℝ) ≤ B)
    (hα : 0 ≤ α) (hup : ∀ n : ℕ, (f n : ℝ) ≤ C * (n : ℝ) ^ α) :
    Filter.limsup (fun n : ℕ => Real.logb (n : ℝ) (f n : ℝ)) Filter.atTop ≤ α := by
  obtain ⟨_, _, _, hcoble⟩ := isBounded_of_bounds hB
  let K : ℝ := max 1 C
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 < K := by linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ n : ℕ in Filter.atTop, Real.logb (n : ℝ) K < ε :=
    (tendsto_logb_const_zero K).eventually (gt_mem_nhds hε)
  refine Filter.limsup_le_of_le hcoble ?_
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with n hnK hn2
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  by_cases hfn : f n = 0
  · simp only [hfn, Nat.cast_zero, Real.logb_zero]; linarith
  · have hpos : (0 : ℝ) < (f n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hfn
    have hle : (f n : ℝ) ≤ K * (n : ℝ) ^ α :=
      (hup n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hlog : Real.logb (n : ℝ) (f n : ℝ) ≤ Real.logb (n : ℝ) K + α := by
      calc Real.logb (n : ℝ) (f n : ℝ)
          ≤ Real.logb (n : ℝ) (K * (n : ℝ) ^ α) := Real.logb_le_logb_of_le hn1 hpos hle
        _ = Real.logb (n : ℝ) K + Real.logb (n : ℝ) ((n : ℝ) ^ α) :=
            Real.logb_mul hK0.ne' (by positivity)
        _ = Real.logb (n : ℝ) K + α := by
            rw [Real.logb_rpow hn0 hn1.ne']
    linarith

private lemma le_liminf_logb_of_bound {f : ℕ → ℕ} {B c β : ℝ} {N₀ : ℕ}
    (hB : ∀ n : ℕ, 2 ≤ n → 0 ≤ Real.logb (n : ℝ) (f n : ℝ) ∧
      Real.logb (n : ℝ) (f n : ℝ) ≤ B)
    (hc : 0 < c) (hlow : ∀ n : ℕ, N₀ ≤ n → c * (n : ℝ) ^ β ≤ (f n : ℝ)) :
    β ≤ Filter.liminf (fun n : ℕ => Real.logb (n : ℝ) (f n : ℝ)) Filter.atTop := by
  obtain ⟨_, _, hcobge, _⟩ := isBounded_of_bounds hB
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ n : ℕ in Filter.atTop, -ε < Real.logb (n : ℝ) c :=
    (tendsto_logb_const_zero c).eventually (lt_mem_nhds (by linarith))
  suffices h : β - ε ≤ Filter.liminf (fun n : ℕ => Real.logb (n : ℝ) (f n : ℝ)) Filter.atTop by
    linarith
  refine Filter.le_liminf_of_le hcobge ?_
  filter_upwards [hev, Filter.eventually_ge_atTop (max 2 N₀)] with n hnc hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnN : N₀ ≤ n := (le_max_right _ _).trans hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : Real.logb (n : ℝ) c + β ≤ Real.logb (n : ℝ) (f n : ℝ) := by
    calc Real.logb (n : ℝ) c + β
        = Real.logb (n : ℝ) c + Real.logb (n : ℝ) ((n : ℝ) ^ β) := by
          rw [Real.logb_rpow hn0 hn1.ne']
      _ = Real.logb (n : ℝ) (c * (n : ℝ) ^ β) :=
          (Real.logb_mul hc.ne' (by positivity)).symm
      _ ≤ Real.logb (n : ℝ) (f n : ℝ) :=
          Real.logb_le_logb_of_le hn1 (by positivity) (hlow n hnN)
  linarith

/-! ### 1. Three-layer Turán exponent supremum (Section 1) -/

/-- Normalized logarithm `log_n ex(n, H)`. -/
noncomputable def logEx (n : ℕ) {W : Type*} (H : SimpleGraph W) : ℝ :=
  Real.logb (n : ℝ) (extremalNumber n H : ℝ)

/-- The class `C_{r, 2}(g)` of connected three-layer graphs with at most `r` parents per
    noninitial vertex, minimum degree `r`, and girth at least `g`. -/
def inClass3 (r g : ℕ) (H : LayeredGraph 2) : Prop :=
  H.InClass r ∧ H.toSimpleGraph.Connected ∧ MinDegEq H.toSimpleGraph r ∧
    GirthAtLeast H.toSimpleGraph g

private lemma logEx_bounds {W : Type*} (H : SimpleGraph W) (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ logEx n H ∧ logEx n H ≤ 2 := by
  refine ⟨logb_nat_nonneg hn, logb_nat_le_rpow hn (by norm_num) ?_⟩
  have h := extremalNumber_le_sq n H
  have hr : (extremalNumber n H : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h
  rwa [show ((n : ℝ) ^ (2 : ℝ)) = (n : ℝ) * (n : ℝ) by norm_num [sq]]

/-- Supremum of `liminf` and `limsup` of `log_n ex(n, H)` over `H ∈ C_{r, 2}(g)`. -/
theorem three_layer_supremum (r g : ℕ) (hr : 2 ≤ r) (hg : 3 ≤ g) :
    sSup { x : ℝ | ∃ H : LayeredGraph 2, inClass3 r g H ∧
      x = Filter.liminf (fun n : ℕ => logEx n H.toSimpleGraph) Filter.atTop } =
      2 - 1 / ((r : ℝ) + 1) ∧
    sSup { x : ℝ | ∃ H : LayeredGraph 2, inClass3 r g H ∧
      x = Filter.limsup (fun n : ℕ => logEx n H.toSimpleGraph) Filter.atTop } =
      2 - 1 / ((r : ℝ) + 1) := by
  set L : ℝ := 2 - 1 / ((r : ℝ) + 1)
  have hL0 : 0 ≤ L := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
    have : 1 / ((r : ℝ) + 1) ≤ 1 := by rwa [div_le_one (by linarith)]
    linarith
  have hsup_le : ∀ H : LayeredGraph 2, inClass3 r g H →
      Filter.limsup (fun n : ℕ => logEx n H.toSimpleGraph) Filter.atTop ≤ L := by
    intro H hH
    obtain ⟨C, _, hup⟩ := (theorem_upper r hr).1 H hH.1
    exact limsup_logb_le_of_bound (logEx_bounds H.toSimpleGraph) hL0 hup
  have hinf_le_sup : ∀ H : LayeredGraph 2,
      Filter.liminf (fun n : ℕ => logEx n H.toSimpleGraph) Filter.atTop ≤
        Filter.limsup (fun n : ℕ => logEx n H.toSimpleGraph) Filter.atTop := by
    intro H
    obtain ⟨hge, hle, _, _⟩ := isBounded_of_bounds (logEx_bounds H.toSimpleGraph)
    exact Filter.liminf_le_limsup hle hge
  have hex_close : ∀ ε : ℝ, 0 < ε → ∃ H : LayeredGraph 2, inClass3 r g H ∧
      L - ε ≤ Filter.liminf (fun n : ℕ => logEx n H.toSimpleGraph) Filter.atTop := by
    intro ε hε
    obtain ⟨C, hC⟩ := theorem_lower r hr ε hε
    obtain ⟨H, hexact, hconn, hmin, _, hgirth, _, _, c, hc, N₀, hlow⟩ := hC g hg
    refine ⟨H, ⟨fun i w => (hexact i w).le, hconn, hmin, hgirth⟩,
      le_liminf_logb_of_bound (logEx_bounds H.toSimpleGraph) hc hlow⟩
  obtain ⟨H₀, hH₀, _⟩ := hex_close 1 one_pos
  constructor
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, H₀, hH₀, rfl⟩ ?_ ?_
    · rintro _ ⟨H, hH, rfl⟩; exact (hinf_le_sup H).trans (hsup_le H hH)
    · intro w hw
      obtain ⟨H, hH, hlo⟩ := hex_close ((L - w) / 2) (by linarith)
      exact ⟨_, ⟨H, hH, rfl⟩, by linarith⟩
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, H₀, hH₀, rfl⟩ ?_ ?_
    · rintro _ ⟨H, hH, rfl⟩; exact hsup_le H hH
    · intro w hw
      obtain ⟨H, hH, hlo⟩ := hex_close ((L - w) / 2) (by linarith)
      exact ⟨_, ⟨H, hH, rfl⟩, by linarith [hinf_le_sup H]⟩

/-! ### 2. Both orientations in a rectangle (Section 3.5, Corollary 7) -/

/-- Two disjoint copies of `H ∈ L_r` joined by a single edge between the copies of `v₀`. -/
def doubleJoin {r : ℕ} (H : StructureL_r r) (v₀ : Fin H.M) :
    SimpleGraph (Bool × H.toLayeredGraph.Vert) where
  Adj p q :=
    (p.1 = q.1 ∧ H.toLayeredGraph.Adj p.2 q.2) ∨
      (p.1 ≠ q.1 ∧ p.2 = H.vVert v₀ ∧ q.2 = H.vVert v₀)
  symm := ⟨by
    rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ (⟨hb, hadj⟩ | ⟨hb, h1, h2⟩)
    · exact Or.inl ⟨hb.symm, H.toLayeredGraph.toSimpleGraph.symm.symm _ _ hadj⟩
    · exact Or.inr ⟨hb.symm, h2, h1⟩⟩
  loopless := ⟨by
    rintro ⟨b, u⟩ (⟨_, hadj⟩ | ⟨hb, _, _⟩)
    · exact H.toLayeredGraph.toSimpleGraph.loopless.irrefl u hadj
    · exact hb rfl⟩

/-- Side condition defining the family `D_{r, g}` of double copies `doubleJoin H v₀`. -/
def IsInD (r g : ℕ) (H : StructureL_r r) (_v₀ : Fin H.M) : Prop :=
  H.toLayeredGraph.toSimpleGraph.Connected ∧
    MinDegEq H.toLayeredGraph.toSimpleGraph r ∧
    GirthAtLeast H.toLayeredGraph.toSimpleGraph g

private lemma layered_adj_val {d : ℕ} {H : LayeredGraph d} {u v : H.Vert}
    (h : H.Adj u v) : u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  rcases u with ⟨i, x⟩
  rcases v with ⟨j, y⟩
  rcases h with ⟨k, hi, hj, _⟩ | ⟨k, hi, hj, _⟩
  · left; subst hi; subst hj; rfl
  · right; subst hi; subst hj; rfl

private lemma layered_adj_symm {d : ℕ} {H : LayeredGraph d} {u v : H.Vert}
    (h : H.Adj u v) : H.Adj v u :=
  H.toSimpleGraph.symm.symm u v h

private lemma copy_adj_val {d : ℕ} {V : Type*} {G : SimpleGraph V} {H : LayeredGraph d}
    (φ : G.Copy H.toSimpleGraph) {u v : V} (h : G.Adj u v) :
    (φ u).1.val + 1 = (φ v).1.val ∨ (φ v).1.val + 1 = (φ u).1.val :=
  layered_adj_val (φ.toHom.map_rel' h)

private lemma layered_adj_succ {d : ℕ} {H : LayeredGraph d} {k : Fin d}
    {x : Fin (H.sz k.castSucc)} {y : Fin (H.sz k.succ)} :
    H.Adj ⟨k.castSucc, x⟩ ⟨k.succ, y⟩ ↔ x ∈ H.parents k y := by
  constructor
  · rintro (⟨m, hi, hj, hmem⟩ | ⟨m, hi, hj, _⟩)
    · have hm : m = k := Fin.castSucc_injective d hi.symm
      subst hm; exact hmem
    · have h1 := congrArg Fin.val hi
      have h2 := congrArg Fin.val hj
      simp at h1 h2; omega
  · intro hx; exact Or.inl ⟨k, rfl, rfl, hx⟩

private lemma structureLr_inClass {r : ℕ} (H : StructureL_r r) : H.toLayeredGraph.InClass r := by
  rintro ⟨i, hi⟩ w
  match i with
  | 0 =>
    change (Finset.univ.image fun j : Fin r => finProdFinEquiv (j, H.parentOf w j)).card ≤ r
    exact Finset.card_image_le.trans (by simp)
  | 1 =>
    exact H.wNbrs_card w

private def doubleJoinInSide {r : ℕ} (H : StructureL_r r) (v₀ : Fin H.M) (b : Bool) :
    H.toLayeredGraph.toSimpleGraph →g doubleJoin H v₀ where
  toFun u := (b, u)
  map_rel' h := Or.inl ⟨rfl, h⟩

private lemma doubleJoin_adj_of_ne_bridge {r : ℕ} {H : StructureL_r r} {v₀ : Fin H.M}
    {x y : Bool × H.toLayeredGraph.Vert} (h : (doubleJoin H v₀).Adj x y)
    (hne : s(x, y) ≠ s((false, H.vVert v₀), (true, H.vVert v₀))) :
    x.1 = y.1 ∧ H.toLayeredGraph.Adj x.2 y.2 := by
  rcases h with ⟨hb, hadj⟩ | ⟨hb, hx, hy⟩
  · exact ⟨hb, hadj⟩
  · exfalso; apply hne
    rcases x with ⟨bx, ux⟩; rcases y with ⟨by_, uy⟩
    dsimp only at hb hx hy; subst hx; subst hy
    cases bx <;> cases by_
    · exact absurd rfl hb
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hb

private lemma doubleJoin_same_side_of_not_mem {r : ℕ} {H : StructureL_r r} {v₀ : Fin H.M} :
    ∀ {x y : Bool × H.toLayeredGraph.Vert} (p : (doubleJoin H v₀).Walk x y),
      s((false, H.vVert v₀), (true, H.vVert v₀)) ∉ p.edges → x.1 = y.1
  | _, _, .nil, _ => rfl
  | _, _, .cons h q, hmem =>
      let ⟨h1, _⟩ := doubleJoin_adj_of_ne_bridge h (fun heq => hmem (by simp [heq]))
      h1.trans (doubleJoin_same_side_of_not_mem q (fun hq => hmem (by simp [hq])))

private lemma doubleJoin_support_fst {r : ℕ} {H : StructureL_r r} {v₀ : Fin H.M} :
    ∀ {x y : Bool × H.toLayeredGraph.Vert} (p : (doubleJoin H v₀).Walk x y),
      s((false, H.vVert v₀), (true, H.vVert v₀)) ∉ p.edges →
      ∀ z ∈ p.support, z.1 = x.1
  | _, _, .nil, _, _, hz => by simp at hz; rw [hz]
  | x, _, .cons h q, hmem, z, hz => by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzq
      · rfl
      · have h1 := (doubleJoin_adj_of_ne_bridge h (fun heq => hmem (by simp [heq]))).1
        exact (doubleJoin_support_fst q (fun hq => hmem (by simp [hq])) z hzq).trans h1.symm

private lemma doubleJoin_not_mem_bridge_of_nodup {r : ℕ} {H : StructureL_r r} {v₀ : Fin H.M} :
    ∀ {x y : Bool × H.toLayeredGraph.Vert} (p : (doubleJoin H v₀).Walk x y),
      p.edges.Nodup → x.1 = y.1 →
      s((false, H.vVert v₀), (true, H.vVert v₀)) ∉ p.edges
  | _, _, .nil, _, _ => by simp
  | x, y, @SimpleGraph.Walk.cons _ _ _ z _ h q, hnd, hxy => by
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
      rcases hnd with ⟨hnotq, hndq⟩
      constructor
      · intro heq
        have hbx : x.1 ≠ z.1 := by
          rcases h with ⟨_, _⟩ | ⟨hb, _, _⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
          · exact hb
        exact hbx (hxy.trans (doubleJoin_same_side_of_not_mem q (heq ▸ hnotq)).symm)
      · intro hqin
        have hne : s(x, z) ≠ s((false, H.vVert v₀), (true, H.vVert v₀)) :=
          fun heq => hnotq (heq.symm ▸ hqin)
        have h1 := (doubleJoin_adj_of_ne_bridge h hne).1
        exact doubleJoin_not_mem_bridge_of_nodup q hndq (h1.symm.trans hxy) hqin

private def doubleJoinProjWalk {r : ℕ} {H : StructureL_r r} {v₀ : Fin H.M} :
    ∀ {x y : Bool × H.toLayeredGraph.Vert} (p : (doubleJoin H v₀).Walk x y),
      s((false, H.vVert v₀), (true, H.vVert v₀)) ∉ p.edges →
      H.toLayeredGraph.toSimpleGraph.Walk x.2 y.2
  | _, _, .nil, _ => .nil
  | _, _, .cons h q, hmem =>
      .cons (doubleJoin_adj_of_ne_bridge h (fun heq => hmem (by simp [heq]))).2
        (doubleJoinProjWalk q (fun hq => hmem (by simp [hq])))

private lemma doubleJoinProjWalk_length {r : ℕ} {H : StructureL_r r} {v₀ : Fin H.M} :
    ∀ {x y : Bool × H.toLayeredGraph.Vert} (p : (doubleJoin H v₀).Walk x y)
      (hmem : s((false, H.vVert v₀), (true, H.vVert v₀)) ∉ p.edges),
      (doubleJoinProjWalk p hmem).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hmem =>
      congrArg (· + 1) (doubleJoinProjWalk_length q (fun hq => hmem (by simp [hq])))

private lemma doubleJoinProjWalk_support {r : ℕ} {H : StructureL_r r} {v₀ : Fin H.M} :
    ∀ {x y : Bool × H.toLayeredGraph.Vert} (p : (doubleJoin H v₀).Walk x y)
      (hmem : s((false, H.vVert v₀), (true, H.vVert v₀)) ∉ p.edges),
      (doubleJoinProjWalk p hmem).support = p.support.map Prod.snd
  | _, _, .nil, _ => rfl
  | x, _, .cons _ q, hmem =>
      congrArg (x.2 :: ·) (doubleJoinProjWalk_support q (fun hq => hmem (by simp [hq])))

private lemma doubleJoinProjWalk_edges {r : ℕ} {H : StructureL_r r} {v₀ : Fin H.M} :
    ∀ {x y : Bool × H.toLayeredGraph.Vert} (p : (doubleJoin H v₀).Walk x y)
      (hmem : s((false, H.vVert v₀), (true, H.vVert v₀)) ∉ p.edges),
      (doubleJoinProjWalk p hmem).edges = p.edges.map (Sym2.map Prod.snd)
  | _, _, .nil, _ => rfl
  | x, _, @SimpleGraph.Walk.cons _ _ _ z _ _ q, hmem =>
      congrArg (s(x.2, z.2) :: ·) (doubleJoinProjWalk_edges q (fun hq => hmem (by simp [hq])))

private lemma doubleJoin_rk_isDegenerate {r : ℕ} (hr : 1 ≤ r)
    (H : StructureL_r r) (v₀ : Fin H.M) :
    IsDegenerate (doubleJoin H v₀) r := by
  let rk : Bool × H.toLayeredGraph.Vert → ℕ
    | (_, ⟨0, _⟩) => 1
    | (_, ⟨1, v⟩) => if v = v₀ then 0 else 2
    | (_, ⟨2, _⟩) => 3
  intro S hS
  obtain ⟨z, hzS, hmax⟩ := Finset.exists_max_image S rk hS
  refine ⟨z, hzS, ?_⟩
  rcases z with ⟨b, ⟨⟨i, hi⟩, u⟩⟩
  match i with
  | 0 =>
    have hsub : (doubleJoin H v₀).neighborSet (b, ⟨⟨0, hi⟩, u⟩) ∩ (S : Set _) ⊆
        {(b, H.vVert v₀)} := by
      rintro ⟨b', ⟨⟨j, hj⟩, u'⟩⟩ ⟨hadj, hu'S⟩
      have hle := hmax (b', ⟨⟨j, hj⟩, u'⟩) hu'S
      change (b = b' ∧ H.toLayeredGraph.Adj ⟨⟨0, hi⟩, u⟩ ⟨⟨j, hj⟩, u'⟩) ∨
        (b ≠ b' ∧ (⟨⟨0, hi⟩, u⟩ : H.toLayeredGraph.Vert) = H.vVert v₀ ∧
          (⟨⟨j, hj⟩, u'⟩ : H.toLayeredGraph.Vert) = H.vVert v₀) at hadj
      rcases hadj with ⟨rfl, hH⟩ | ⟨_, hEq, _⟩
      · have hv := layered_adj_val hH
        match j with
        | 0 => simp at hv
        | 1 =>
          change (if u' = v₀ then 0 else 2) ≤ 1 at hle
          split_ifs at hle with hu'
          · subst hu'; rfl
          · omega
        | 2 => simp at hv
      · have := congrArg (fun t => t.1.val) hEq; simp [StructureL_r.vVert] at this
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)).trans hr
  | 1 =>
    by_cases hu : u = v₀
    · subst hu
      have hsub : (doubleJoin H u).neighborSet (b, ⟨⟨1, hi⟩, u⟩) ∩ (S : Set _) ⊆
          {(!b, H.vVert u)} := by
        rintro ⟨b', ⟨⟨j, hj⟩, u'⟩⟩ ⟨hadj, hu'S⟩
        have hle := hmax (b', ⟨⟨j, hj⟩, u'⟩) hu'S
        change (b = b' ∧ H.toLayeredGraph.Adj ⟨⟨1, hi⟩, u⟩ ⟨⟨j, hj⟩, u'⟩) ∨
          (b ≠ b' ∧ (⟨⟨1, hi⟩, u⟩ : H.toLayeredGraph.Vert) = H.vVert u ∧
            (⟨⟨j, hj⟩, u'⟩ : H.toLayeredGraph.Vert) = H.vVert u) at hadj
        rcases hadj with ⟨rfl, hH⟩ | ⟨hbne, _, h2⟩
        · have hv := layered_adj_val hH
          match j with
          | 0 => simp [rk] at hle
          | 1 => simp at hv
          | 2 => simp [rk] at hle
        · have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
          subst hb'; exact Set.mem_singleton_iff.mpr (Prod.ext rfl h2)
      exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)).trans hr
    · have hsub : (doubleJoin H v₀).neighborSet (b, ⟨⟨1, hi⟩, u⟩) ∩ (S : Set _) ⊆
          (((H.toLayeredGraph.parents 0 u).image
            fun x => (b, (⟨0, x⟩ : H.toLayeredGraph.Vert)) : Finset _) : Set _) := by
        rintro ⟨b', ⟨⟨j, hj⟩, u'⟩⟩ ⟨hadj, hu'S⟩
        have hle := hmax (b', ⟨⟨j, hj⟩, u'⟩) hu'S
        change (b = b' ∧ H.toLayeredGraph.Adj ⟨⟨1, hi⟩, u⟩ ⟨⟨j, hj⟩, u'⟩) ∨
          (b ≠ b' ∧ (⟨⟨1, hi⟩, u⟩ : H.toLayeredGraph.Vert) = H.vVert v₀ ∧
            (⟨⟨j, hj⟩, u'⟩ : H.toLayeredGraph.Vert) = H.vVert v₀) at hadj
        rcases hadj with ⟨rfl, hH⟩ | ⟨_, h1, _⟩
        · have hv := layered_adj_val hH
          match j with
          | 0 =>
            simp only [Finset.mem_coe, Finset.mem_image]
            refine ⟨u', (layered_adj_succ (k := 0)).mp (layered_adj_symm hH), rfl⟩
          | 1 => simp at hv
          | 2 => change 3 ≤ (if u = v₀ then 0 else 2) at hle; split_ifs at hle; omega
        · cases h1; exact absurd rfl hu
      calc _ ≤ ((H.toLayeredGraph.parents 0 u).image
              fun x => (b, (⟨0, x⟩ : H.toLayeredGraph.Vert))).card :=
            (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
        _ ≤ (H.toLayeredGraph.parents 0 u).card := Finset.card_image_le
        _ ≤ r := structureLr_inClass H 0 u
  | 2 =>
    have hsub : (doubleJoin H v₀).neighborSet (b, ⟨⟨2, hi⟩, u⟩) ∩ (S : Set _) ⊆
        (((H.wNbrs u).image fun v => (b, H.vVert v) : Finset _) : Set _) := by
      rintro ⟨b', ⟨⟨j, hj⟩, u'⟩⟩ ⟨hadj, _⟩
      change (b = b' ∧ H.toLayeredGraph.Adj ⟨⟨2, hi⟩, u⟩ ⟨⟨j, hj⟩, u'⟩) ∨
        (b ≠ b' ∧ (⟨⟨2, hi⟩, u⟩ : H.toLayeredGraph.Vert) = H.vVert v₀ ∧
          (⟨⟨j, hj⟩, u'⟩ : H.toLayeredGraph.Vert) = H.vVert v₀) at hadj
      rcases hadj with ⟨rfl, hH⟩ | ⟨_, h1, _⟩
      · have hv := layered_adj_val hH
        match j with
        | 0 => simp at hv
        | 1 =>
          simp only [Finset.mem_coe, Finset.mem_image]
          refine ⟨u', ?_, rfl⟩
          exact (H.adj_vVert_wVert u' u).mp
            (H.toLayeredGraph.toSimpleGraph.symm.symm _ _ hH)
        | 2 => simp at hv
      · have := congrArg (fun t => t.1.val) h1; simp [StructureL_r.vVert] at this
    calc _ ≤ ((H.wNbrs u).image fun v => (b, H.vVert v)).card :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
      _ ≤ (H.wNbrs u).card := Finset.card_image_le
      _ ≤ r := H.wNbrs_card u

/-- Basic structural invariants of `F = doubleJoin H v₀ ∈ D_{r, g}` (Section 3.5). -/
theorem doubleJoin_props {r g : ℕ} (hr : 2 ≤ r) (_hg : 3 ≤ g)
    (H : StructureL_r r) (v₀ : Fin H.M) (hD : IsInD r g H v₀) :
    (doubleJoin H v₀).Connected ∧
      IsBipartite (doubleJoin H v₀) ∧
      GirthAtLeast (doubleJoin H v₀) g ∧
      MinDegEq (doubleJoin H v₀) r ∧
      DegeneracyEq (doubleJoin H v₀) r := by
  obtain ⟨hconn, hmin, hgirth⟩ := hD
  have hne : Nonempty (Bool × H.toLayeredGraph.Vert) := ⟨(false, H.vVert v₀)⟩
  have hConn : (doubleJoin H v₀).Connected := by
    refine ⟨fun ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ => ?_⟩
    by_cases hb : b₁ = b₂
    · subst hb
      obtain ⟨w⟩ := hconn u₁ u₂
      exact ⟨w.map (doubleJoinInSide H v₀ b₁)⟩
    · obtain ⟨w₁⟩ := hconn u₁ (H.vVert v₀)
      obtain ⟨w₂⟩ := hconn (H.vVert v₀) u₂
      exact ⟨(w₁.map (doubleJoinInSide H v₀ b₁)).append
        (.cons (show (doubleJoin H v₀).Adj (b₁, H.vVert v₀) (b₂, H.vVert v₀) from
          Or.inr ⟨hb, rfl, rfl⟩) (w₂.map (doubleJoinInSide H v₀ b₂)))⟩
  have hBip : IsBipartite (doubleJoin H v₀) := by
    refine ⟨fun ⟨b, u⟩ => xor b (decide (u.1.val % 2 = 0)), ?_⟩
    rintro ⟨b₁, u₁⟩ ⟨b₂, u₂⟩ hadj
    change (b₁ = b₂ ∧ H.toLayeredGraph.Adj u₁ u₂) ∨
      (b₁ ≠ b₂ ∧ u₁ = H.vVert v₀ ∧ u₂ = H.vVert v₀) at hadj
    rcases hadj with ⟨rfl, hH⟩ | ⟨hb, h1, h2⟩
    · have hv := layered_adj_val hH
      have hne : decide (u₁.1.val % 2 = 0) ≠ decide (u₂.1.val % 2 = 0) := by
        intro heq; simp only [decide_eq_decide] at heq; omega
      cases b₁ <;> simp [hne]
    · subst h1; subst h2; cases b₁ <;> cases b₂ <;> simp_all
  have hGirth : GirthAtLeast (doubleJoin H v₀) g := by
    intro x p hp
    have hnot : s((false, H.vVert v₀), (true, H.vVert v₀)) ∉ p.edges :=
      doubleJoin_not_mem_bridge_of_nodup p hp.edges_nodup rfl
    let p' := doubleJoinProjWalk p hnot
    have hp'_cyc : p'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [doubleJoinProjWalk_edges]
        refine hp.edges_nodup.map_on ?_
        intro e₁ he₁ e₂ he₂ heq
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have ha₁ := doubleJoin_support_fst p hnot a₁ (p.fst_mem_support_of_mem_edges he₁)
            have hb₁ := doubleJoin_support_fst p hnot b₁ (p.snd_mem_support_of_mem_edges he₁)
            have ha₂ := doubleJoin_support_fst p hnot a₂ (p.fst_mem_support_of_mem_edges he₂)
            have hb₂ := doubleJoin_support_fst p hnot b₂ (p.snd_mem_support_of_mem_edges he₂)
            change s(a₁.2, b₁.2) = s(a₂.2, b₂.2) at heq
            simp only [Sym2.eq_iff] at heq ⊢
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Prod.ext (ha₁.trans ha₂.symm) h1, Prod.ext (hb₁.trans hb₂.symm) h2⟩
            · exact Or.inr ⟨Prod.ext (ha₁.trans hb₂.symm) h1, Prod.ext (hb₁.trans ha₂.symm) h2⟩
      · intro hnil
        have hlen : p.length = 0 := by
          rw [← doubleJoinProjWalk_length p hnot]; exact congrArg SimpleGraph.Walk.length hnil
        exact hp.ne_nil (by cases p with | nil => rfl | cons _ _ => simp at hlen)
      · rw [doubleJoinProjWalk_support, ← List.map_tail]
        refine hp.support_nodup.map_on ?_
        intro a ha b hb heq
        exact Prod.ext
          ((doubleJoin_support_fst p hnot a (List.mem_of_mem_tail ha)).trans
            (doubleJoin_support_fst p hnot b (List.mem_of_mem_tail hb)).symm)
          heq
    rw [← doubleJoinProjWalk_length p hnot]
    exact hgirth p' hp'_cyc
  have hMinGe : MinDegGe (doubleJoin H v₀) r := by
    rintro ⟨b, u⟩
    have h1 := hmin.1 u
    have h2 : (H.toLayeredGraph.toSimpleGraph.neighborSet u).ncard ≤
        ((doubleJoin H v₀).neighborSet (b, u)).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun w => (b, w))
        (fun w hw => Or.inl ⟨rfl, hw⟩)
        (fun _ _ _ _ heq => (Prod.mk.inj heq).2) (Set.toFinite _)
    exact h1.trans h2
  have hDeg : IsDegenerate (doubleJoin H v₀) r := doubleJoin_rk_isDegenerate (by omega) H v₀
  have hMinWitness : ∃ z : Bool × H.toLayeredGraph.Vert,
      ((doubleJoin H v₀).neighborSet z).ncard = r := by
    by_cases hW : 0 < H.Wsz
    · let w₀ : Fin H.Wsz := ⟨0, hW⟩
      refine ⟨(false, H.wVert w₀), le_antisymm ?_ (hMinGe _)⟩
      have hsub : (doubleJoin H v₀).neighborSet (false, H.wVert w₀) ⊆
          (((H.wNbrs w₀).image fun v => (false, H.vVert v) : Finset _) : Set _) := by
        rintro ⟨b', ⟨⟨j, hj⟩, u'⟩⟩ hadj
        change (false = b' ∧ H.toLayeredGraph.Adj (H.wVert w₀) ⟨⟨j, hj⟩, u'⟩) ∨
          (false ≠ b' ∧ H.wVert w₀ = H.vVert v₀ ∧
            (⟨⟨j, hj⟩, u'⟩ : H.toLayeredGraph.Vert) = H.vVert v₀) at hadj
        rcases hadj with ⟨rfl, hH⟩ | ⟨_, h1, _⟩
        · have hv := layered_adj_val hH
          match j with
          | 0 => simp [StructureL_r.wVert] at hv
          | 1 =>
            simp only [Finset.mem_coe, Finset.mem_image]
            exact ⟨u', (H.adj_vVert_wVert u' w₀).mp
              (H.toLayeredGraph.toSimpleGraph.symm.symm _ _ hH), rfl⟩
          | 2 => simp [StructureL_r.wVert] at hv
        · have := congrArg (fun t => t.1.val) h1
          simp [StructureL_r.wVert, StructureL_r.vVert] at this
      calc _ ≤ ((H.wNbrs w₀).image fun v => (false, H.vVert v)).card :=
            (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
        _ ≤ (H.wNbrs w₀).card := Finset.card_image_le
        _ ≤ r := H.wNbrs_card w₀
    · have hW0 : H.Wsz = 0 := by omega
      let j₀ : Fin r := ⟨0, by omega⟩
      let p₀ := H.pVert j₀ (H.parentOf v₀ j₀)
      have hp0_deg : 2 ≤ (H.toLayeredGraph.toSimpleGraph.neighborSet p₀).ncard :=
        hr.trans (hmin.1 p₀)
      have hsub_p0 : H.toLayeredGraph.toSimpleGraph.neighborSet p₀ ⊆
          ((Finset.univ.image H.vVert : Finset _) : Set _) := by
        rintro ⟨⟨j, hj⟩, u'⟩ hH
        change H.toLayeredGraph.Adj p₀ ⟨⟨j, hj⟩, u'⟩ at hH
        have hv := layered_adj_val hH
        match j with
        | 0 => simp [p₀, StructureL_r.pVert] at hv
        | 1 => exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        | 2 => simp [p₀, StructureL_r.pVert] at hv
      have hM2 : 2 ≤ H.M := by
        calc 2 ≤ (H.toLayeredGraph.toSimpleGraph.neighborSet p₀).ncard := hp0_deg
          _ ≤ (Finset.univ.image H.vVert : Finset _).card :=
              (Set.ncard_le_ncard hsub_p0 (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
          _ ≤ (Finset.univ : Finset (Fin H.M)).card := Finset.card_image_le
          _ = H.M := Fintype.card_fin H.M
      obtain ⟨v₁, _, hv₁ne⟩ : ∃ v₁ ∈ (Finset.univ : Finset (Fin H.M)), v₁ ≠ v₀ :=
        Finset.exists_mem_ne (by simpa using (by omega : 1 < H.M)) v₀
      refine ⟨(false, H.vVert v₁), le_antisymm ?_ (hMinGe _)⟩
      have hsub : (doubleJoin H v₀).neighborSet (false, H.vVert v₁) ⊆
          (((H.toLayeredGraph.parents 0 v₁).image
            fun x => (false, (⟨0, x⟩ : H.toLayeredGraph.Vert)) : Finset _) : Set _) := by
        rintro ⟨b', ⟨⟨j, hj⟩, u'⟩⟩ hadj
        change (false = b' ∧ H.toLayeredGraph.Adj (H.vVert v₁) ⟨⟨j, hj⟩, u'⟩) ∨
          (false ≠ b' ∧ H.vVert v₁ = H.vVert v₀ ∧
            (⟨⟨j, hj⟩, u'⟩ : H.toLayeredGraph.Vert) = H.vVert v₀) at hadj
        rcases hadj with ⟨rfl, hH⟩ | ⟨_, h1, _⟩
        · have hv := layered_adj_val hH
          match j with
          | 0 =>
            simp only [Finset.mem_coe, Finset.mem_image]
            exact ⟨u', (layered_adj_succ (k := 0)).mp (layered_adj_symm hH), rfl⟩
          | 1 => simp [StructureL_r.vVert] at hv
          | 2 => exact absurd u'.isLt (by simp [StructureL_r.toLayeredGraph, hW0])
        · cases h1; exact absurd rfl hv₁ne
      calc _ ≤ ((H.toLayeredGraph.parents 0 v₁).image
              fun x => (false, (⟨0, x⟩ : H.toLayeredGraph.Vert))).card :=
            (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset _)
        _ ≤ (H.toLayeredGraph.parents 0 v₁).card := Finset.card_image_le
        _ ≤ r := structureLr_inClass H 0 v₁
  refine ⟨hConn, hBip, hGirth, ⟨hMinGe, hMinWitness⟩, @degeneracyEq_of_minDegGe _ _ hne _ _ hDeg hMinGe⟩

private def BipGraph.swap {V₁ V₂ : Type*} (G : BipGraph V₁ V₂) : BipGraph V₂ V₁ :=
  ⟨fun b a => G.adj a b⟩

private lemma bipGraph_swap_adj {V₁ V₂ : Type*} {G : BipGraph V₁ V₂}
    {x y : V₂ ⊕ V₁} (h : G.swap.toSimpleGraph.Adj x y) :
    G.toSimpleGraph.Adj x.swap y.swap := by
  cases x <;> cases y
  · exact h.elim
  · exact h
  · exact h
  · exact h.elim

private lemma bipGraph_swap_edgeCount {V₁ V₂ : Type*} (G : BipGraph V₁ V₂) :
    G.swap.edgeCount = G.edgeCount := by
  unfold BipGraph.edgeCount BipGraph.swap
  refine Set.ncard_congr (fun p _ => p.swap) (fun _ h => h)
    (fun _ _ _ _ h => Prod.swap_injective h) (fun p hp => ⟨p.swap, hp, rfl⟩)

private def RightRobust {r a b : ℕ} (H : StructureL_r r) (v₀ : Fin H.M)
    (G : BipGraph (Fin a) (Fin b)) (v : Fin b) : Prop :=
  ∀ S : Finset (Fin a ⊕ Fin b), S.card ≤ Fintype.card H.toLayeredGraph.Vert →
    Sum.inr v ∉ S →
    ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy G.toSimpleGraph,
      φ (H.vVert v₀) = Sum.inr v ∧ ∀ z, φ z ∉ S

private lemma adjMax_two_eq (r : ℕ) :
    evenAdjMax (fun _ : Fin 2 => r) = r + 1 ∧ oddAdjMax (fun _ : Fin 2 => r) = r + 1 := by
  constructor
  · apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      unfold adjBound; dsimp only; split_ifs <;> omega
    · refine le_trans ?_ (Finset.le_sup (f := adjBound (fun _ : Fin 2 => r)) (b := (2 : Fin 3))
        (by decide))
      unfold adjBound; simp
  · apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      unfold adjBound; dsimp only; split_ifs <;> omega
    · refine le_trans ?_ (Finset.le_sup (f := adjBound (fun _ : Fin 2 => r)) (b := (1 : Fin 3))
        (by decide))
      unfold adjBound; simp

private lemma bernoulli_half_sum_pattern {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (hdisj : Disjoint A B) :
    ∑ M ∈ Finset.univ.filter (fun M : α → Bool =>
        (∀ x ∈ A, M x = true) ∧ (∀ y ∈ B, M y = false)),
      bernoulliWeight (1 / 2 : ℝ) M = (1 / 2 : ℝ) ^ (A.card + B.card) := by
  let flip : (α → Bool) → (α → Bool) := fun M w => if w ∈ B then !M w else M w
  have hflip_inv : ∀ M, flip (flip M) = M := by
    intro M; funext w; simp only [flip]; split_ifs <;> simp
  have hwt : ∀ M, bernoulliWeight (1 / 2 : ℝ) (flip M) = bernoulliWeight (1 / 2 : ℝ) M := by
    intro M; unfold bernoulliWeight
    refine Finset.prod_congr rfl fun w _ => ?_
    cases M w <;> simp [flip] <;> split_ifs <;> norm_num
  rw [← Finset.card_union_of_disjoint hdisj, ← bernoulli_sum_filter_all_true (A ∪ B) (1 / 2 : ℝ)]
  refine Finset.sum_bij (fun M _ => flip M) ?_ ?_ ?_ (fun M _ => (hwt M).symm)
  · intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hM ⊢
    rintro w (hwA | hwB)
    · have hwB' : w ∉ B := Finset.disjoint_left.mp hdisj hwA
      simp [flip, hwB', hM.1 w hwA]
    · simp [flip, hwB, hM.2 w hwB]
  · intro M₁ _ M₂ _ heq
    have := congrArg flip heq; rwa [hflip_inv, hflip_inv] at this
  · intro M' hM'
    refine ⟨flip M', ?_, hflip_inv M'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hM' ⊢
    constructor
    · intro x hx
      have hxB : x ∉ B := Finset.disjoint_left.mp hdisj hx
      simp [flip, hxB, hM' x (Or.inl hx)]
    · intro y hy
      simp [flip, hy, hM' y (Or.inr hy)]

private lemma nonrobust_right_edges_le {r a b : ℕ} (hr : 1 ≤ r)
    (H : StructureL_r r) (v₀ : Fin H.M) (G : BipGraph (Fin a) (Fin b))
    {C₀ : ℝ} (hC0_nn : 0 ≤ C₀)
    (hrect : ∀ (a' b' : ℕ) (G' : BipGraph (Fin a') (Fin b')),
      (¬ ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy G'.toSimpleGraph,
        ∀ v : H.toLayeredGraph.Vert,
          if v.1.val % 2 = 0 then (∃ x, φ v = Sum.inl x) else (∃ y, φ v = Sum.inr y)) →
      (G'.edgeCount : ℝ) ≤
        C₀ * ((b' : ℝ) * (a' : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) +
              (a' : ℝ) * (b' : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)))) :
    ((Finset.univ.filter fun p : Fin a × Fin b =>
        G.adj p.1 p.2 ∧ ¬ RightRobust H v₀ G p.2).card : ℝ) ≤
      (Fintype.card H.toLayeredGraph.Vert : ℝ) * (b : ℝ) +
        (2 : ℝ) ^ (Fintype.card H.toLayeredGraph.Vert + 2) *
          (C₀ * ((b : ℝ) * (a : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) +
                 (a : ℝ) * (b : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)))) := by
  let h : ℕ := Fintype.card H.toLayeredGraph.Vert
  have hblk_ex : ∀ v : Fin b, ¬ RightRobust H v₀ G v →
      ∃ S : Finset (Fin a ⊕ Fin b), S.card ≤ h ∧ Sum.inr v ∉ S ∧
        ∀ φ : H.toLayeredGraph.toSimpleGraph.Copy G.toSimpleGraph,
          φ (H.vVert v₀) = Sum.inr v → ∃ z, φ z ∈ S := by
    intro v hv
    unfold RightRobust at hv
    push Not at hv
    exact hv
  let blk : Fin b → Finset (Fin a ⊕ Fin b) := fun v =>
    if hv : RightRobust H v₀ G v then ∅ else Classical.choose (hblk_ex v hv)
  have hblk_card : ∀ v, (blk v).card ≤ h := by
    intro v; dsimp only [blk]; split_ifs with hv
    · simp
    · exact (Classical.choose_spec (hblk_ex v hv)).1
  have hblk_not_self : ∀ v, Sum.inr v ∉ blk v := by
    intro v; dsimp only [blk]; split_ifs with hv
    · simp
    · exact (Classical.choose_spec (hblk_ex v hv)).2.1
  have hblk_spec : ∀ v, ¬ RightRobust H v₀ G v →
      ∀ φ : H.toLayeredGraph.toSimpleGraph.Copy G.toSimpleGraph,
        φ (H.vVert v₀) = Sum.inr v → ∃ z, φ z ∈ blk v := by
    intro v hv; simp only [blk, hv, ↓reduceDIte]
    exact (Classical.choose_spec (hblk_ex v hv)).2.2
  let Ebad := Finset.univ.filter fun p : Fin a × Fin b =>
    G.adj p.1 p.2 ∧ ¬ RightRobust H v₀ G p.2
  let Ehit := Ebad.filter fun p => Sum.inl p.1 ∈ blk p.2
  let Eclean := Ebad.filter fun p => Sum.inl p.1 ∉ blk p.2
  have hsplit : Ebad.card ≤ Ehit.card + Eclean.card := by
    calc Ebad.card
        ≤ (Ehit ∪ Eclean).card := Finset.card_le_card fun p hp => by
          by_cases hmem : Sum.inl p.1 ∈ blk p.2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hmem⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hmem⟩)
      _ ≤ Ehit.card + Eclean.card := Finset.card_union_le _ _
  have hhit_le : Ehit.card ≤ h * b := by
    have hsub : Ehit ⊆ Finset.univ.biUnion fun v : Fin b =>
        (Finset.univ.filter fun u : Fin a => Sum.inl u ∈ blk v).image fun u => (u, v) := by
      intro ⟨u, v⟩ hp
      simp only [Ehit, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image] at hp ⊢
      exact ⟨v, u, hp.2, rfl⟩
    calc Ehit.card
        ≤ ∑ v : Fin b, ((Finset.univ.filter fun u : Fin a => Sum.inl u ∈ blk v).image
            fun u => (u, v)).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _v : Fin b, h := Finset.sum_le_sum fun v _ => by
          calc _ ≤ (Finset.univ.filter fun u : Fin a => Sum.inl u ∈ blk v).card :=
                Finset.card_image_le
            _ ≤ (blk v).card := Finset.card_le_card_of_injOn Sum.inl
                (fun u hu => (Finset.mem_filter.mp hu).2)
                (fun _ _ _ _ heq => Sum.inl.inj heq)
            _ ≤ h := hblk_card v
      _ = h * b := by simp [mul_comm]
  set B : ℝ := C₀ * ((b : ℝ) * (a : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) +
    (a : ℝ) * (b : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)))
  have hexp0 : 0 ≤ 1 - 1 / ((r : ℝ) + 1) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
    rw [sub_nonneg, div_le_one (by linarith)]; exact hr1
  have hclean_M : ∀ M : Fin a ⊕ Fin b → Bool,
      ((Eclean.filter fun p => M (Sum.inl p.1) = true ∧ M (Sum.inr p.2) = true ∧
          ∀ w ∈ blk p.2, M w = false).card : ℝ) ≤ B := by
    intro M
    let U := Finset.univ.filter fun u : Fin a => M (Sum.inl u) = true
    let V := Finset.univ.filter fun v : Fin b =>
      ¬ RightRobust H v₀ G v ∧ M (Sum.inr v) = true ∧ ∀ w ∈ blk v, M w = false
    let e₁ : Fin U.card ≃ { u : Fin a // u ∈ U } := U.equivFin.symm
    let e₂ : Fin V.card ≃ { v : Fin b // v ∈ V } := V.equivFin.symm
    let GM : BipGraph (Fin U.card) (Fin V.card) := ⟨fun i j => G.adj (e₁ i).1 (e₂ j).1⟩
    have hfree : ¬ ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy GM.toSimpleGraph,
        ∀ v : H.toLayeredGraph.Vert,
          if v.1.val % 2 = 0 then (∃ x, φ v = Sum.inl x) else (∃ y, φ v = Sum.inr y) := by
      rintro ⟨φ, hori⟩
      have hmid := hori (H.vVert v₀)
      simp only [StructureL_r.vVert] at hmid
      obtain ⟨j₀, hj₀⟩ := hmid
      let lift : Fin U.card ⊕ Fin V.card → Fin a ⊕ Fin b :=
        Sum.map (fun i => (e₁ i).1) (fun j => (e₂ j).1)
      have hlift_inj : Function.Injective lift :=
        (Subtype.val_injective.comp e₁.injective).sumMap (Subtype.val_injective.comp e₂.injective)
      let φG : H.toLayeredGraph.toSimpleGraph.Copy G.toSimpleGraph :=
        ⟨⟨fun z => lift (φ z), @fun z₁ z₂ hadj => by
          have h' : GM.toSimpleGraph.Adj (φ z₁) (φ z₂) := φ.toHom.map_rel' hadj
          cases h1 : φ z₁ <;> cases h2 : φ z₂ <;> rw [h1, h2] at h' <;>
            simp only [lift, Sum.map_inl, Sum.map_inr, GM, BipGraph.toSimpleGraph] at h' ⊢
          · exact h'
          · exact h'⟩, hlift_inj.comp φ.injective⟩
      have hv₀_mem : (e₂ j₀).1 ∈ V := (e₂ j₀).2
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hv₀_mem
      have hφv₀ : φG (H.vVert v₀) = Sum.inr (e₂ j₀).1 := by
        change lift (φ ⟨1, v₀⟩) = _; rw [hj₀]; rfl
      obtain ⟨z, hz⟩ := hblk_spec (e₂ j₀).1 hv₀_mem.1 φG hφv₀
      have hfalse : M (φG z) = false := hv₀_mem.2.2 _ hz
      cases hφz : φ z with
      | inl i =>
        have htrue : M (Sum.inl (e₁ i).1) = true := (Finset.mem_filter.mp (e₁ i).2).2
        have : φG z = Sum.inl (e₁ i).1 := by change lift (φ z) = _; rw [hφz]; rfl
        rw [this] at hfalse; exact Bool.false_ne_true (hfalse.symm.trans htrue)
      | inr j =>
        have htrue : M (Sum.inr (e₂ j).1) = true := (Finset.mem_filter.mp (e₂ j).2).2.2.1
        have : φG z = Sum.inr (e₂ j).1 := by change lift (φ z) = _; rw [hφz]; rfl
        rw [this] at hfalse; exact Bool.false_ne_true (hfalse.symm.trans htrue)
    have hcard_le : (Eclean.filter fun p => M (Sum.inl p.1) = true ∧ M (Sum.inr p.2) = true ∧
        ∀ w ∈ blk p.2, M w = false).card ≤ GM.edgeCount := by
      unfold BipGraph.edgeCount
      rw [← Set.ncard_coe_finset]
      let g : Fin U.card × Fin V.card → Fin a × Fin b := fun q => ((e₁ q.1).1, (e₂ q.2).1)
      have hsub : ((Eclean.filter fun p => M (Sum.inl p.1) = true ∧ M (Sum.inr p.2) = true ∧
          ∀ w ∈ blk p.2, M w = false : Finset _) : Set _) ⊆
          g '' { q : Fin U.card × Fin V.card | GM.adj q.1 q.2 } := by
        rintro ⟨u, v⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Eclean, Ebad, Finset.mem_univ,
          true_and] at hp
        have huU : u ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1⟩
        have hvV : v ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1.1.2, hp.2.2⟩
        refine ⟨(e₁.symm ⟨u, huU⟩, e₂.symm ⟨v, hvV⟩), ?_, ?_⟩
        · change G.adj (e₁ (e₁.symm _)).1 (e₂ (e₂.symm _)).1
          rw [e₁.apply_symm_apply, e₂.apply_symm_apply]
          exact hp.1.1.1
        · dsimp only [g]
          rw [e₁.apply_symm_apply, e₂.apply_symm_apply]
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (Set.ncard_image_le (Set.toFinite _))
    have ha_le : (U.card : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast (Finset.card_le_univ U).trans_eq (Fintype.card_fin a)
    have hb_le : (V.card : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast (Finset.card_le_univ V).trans_eq (Fintype.card_fin b)
    calc ((Eclean.filter fun p => M (Sum.inl p.1) = true ∧ M (Sum.inr p.2) = true ∧
            ∀ w ∈ blk p.2, M w = false).card : ℝ)
        ≤ (GM.edgeCount : ℝ) := by exact_mod_cast hcard_le
      _ ≤ C₀ * ((V.card : ℝ) * (U.card : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) +
            (U.card : ℝ) * (V.card : ℝ) ^ (1 - 1 / ((r : ℝ) + 1))) := hrect _ _ GM hfree
      _ ≤ B := by
        dsimp only [B]
        refine mul_le_mul_of_nonneg_left ?_ hC0_nn
        gcongr
  have hclean_le : (Eclean.card : ℝ) ≤ (2 : ℝ) ^ (h + 2) * B := by
    let P : (Fin a ⊕ Fin b → Bool) → Fin a × Fin b → Prop := fun M p =>
      M (Sum.inl p.1) = true ∧ M (Sum.inr p.2) = true ∧ ∀ w ∈ blk p.2, M w = false
    have hwt_nn : ∀ M : Fin a ⊕ Fin b → Bool, 0 ≤ bernoulliWeight (1 / 2 : ℝ) M :=
      bernoulliWeight_nonneg (by norm_num) (by norm_num)
    have hup_sum : ∑ M : Fin a ⊕ Fin b → Bool,
        bernoulliWeight (1 / 2 : ℝ) M * ((Eclean.filter fun p => P M p).card : ℝ) ≤ B := by
      calc _ ≤ ∑ M : Fin a ⊕ Fin b → Bool, bernoulliWeight (1 / 2 : ℝ) M * B :=
            Finset.sum_le_sum fun M _ => mul_le_mul_of_nonneg_left (hclean_M M) (hwt_nn M)
        _ = (∑ M : Fin a ⊕ Fin b → Bool, bernoulliWeight (1 / 2 : ℝ) M) * B :=
            (Finset.sum_mul _ _ _).symm
        _ = B := by rw [bernoulli_sum_eq_one, one_mul]
    have hlo_sum : (1 / 2 : ℝ) ^ (h + 2) * (Eclean.card : ℝ) ≤
        ∑ M : Fin a ⊕ Fin b → Bool,
          bernoulliWeight (1 / 2 : ℝ) M * ((Eclean.filter fun p => P M p).card : ℝ) := by
      have hswap : ∑ M : Fin a ⊕ Fin b → Bool,
          bernoulliWeight (1 / 2 : ℝ) M * ((Eclean.filter fun p => P M p).card : ℝ) =
          ∑ p ∈ Eclean, ∑ M ∈ Finset.univ.filter (fun M => P M p),
            bernoulliWeight (1 / 2 : ℝ) M := by
        simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
          Finset.mul_sum, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
      rw [hswap]
      calc (1 / 2 : ℝ) ^ (h + 2) * (Eclean.card : ℝ)
          = ∑ _p ∈ Eclean, (1 / 2 : ℝ) ^ (h + 2) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ Eclean, ∑ M ∈ Finset.univ.filter (fun M => P M p),
              bernoulliWeight (1 / 2 : ℝ) M := by
          refine Finset.sum_le_sum fun ⟨u, v⟩ hp => ?_
          have hu_not : Sum.inl u ∉ blk v := (Finset.mem_filter.mp hp).2
          have hv_not : Sum.inr v ∉ blk v := hblk_not_self v
          let A : Finset (Fin a ⊕ Fin b) := {Sum.inl u, Sum.inr v}
          have hdisj : Disjoint A (blk v) := by
            rw [Finset.disjoint_left]
            intro w hw
            simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          have hfilt : (Finset.univ.filter fun M => P M (u, v)) =
              Finset.univ.filter fun M : Fin a ⊕ Fin b → Bool =>
                (∀ x ∈ A, M x = true) ∧ (∀ y ∈ blk v, M y = false) := by
            ext M; simp [P, A, and_assoc]
          rw [hfilt, bernoulli_half_sum_pattern A (blk v) hdisj]
          have hcard_A : A.card ≤ 2 := Finset.card_le_two
          have hcard_sum : A.card + (blk v).card ≤ h + 2 := by
            have := hblk_card v; omega
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_sum
    have hpow_mul : (2 : ℝ) ^ (h + 2) * (1 / 2 : ℝ) ^ (h + 2) = 1 := by
      rw [← mul_pow]; norm_num
    have hcomb : (1 / 2 : ℝ) ^ (h + 2) * (Eclean.card : ℝ) ≤ B := hlo_sum.trans hup_sum
    calc (Eclean.card : ℝ)
        = (2 : ℝ) ^ (h + 2) * ((1 / 2 : ℝ) ^ (h + 2) * (Eclean.card : ℝ)) := by
          rw [← mul_assoc, hpow_mul, one_mul]
      _ ≤ (2 : ℝ) ^ (h + 2) * B := mul_le_mul_of_nonneg_left hcomb (by positivity)
  have hsplit_r : (Ebad.card : ℝ) ≤ (Ehit.card : ℝ) + (Eclean.card : ℝ) := by exact_mod_cast hsplit
  have hhit_r : (Ehit.card : ℝ) ≤ (h : ℝ) * (b : ℝ) := by exact_mod_cast hhit_le
  linarith

private lemma zarankiewicz_doubleJoin_upper_rect (r : ℕ) (hr : 2 ≤ r)
    (H : StructureL_r r) (v₀ : Fin H.M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : ℕ), x ≤ y →
      (zarankiewicz x y (doubleJoin H v₀) : ℝ) ≤
        C * (y : ℝ) * (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) := by
  obtain ⟨C₀, hC₀, hrect₀⟩ := theorem_rect_orig (d := 2) le_rfl (fun _ => r) (fun _ => by omega)
    H.toLayeredGraph (structureLr_inClass H)
  obtain ⟨heven, hodd⟩ := adjMax_two_eq r
  rw [heven, hodd, Nat.cast_add, Nat.cast_one] at hrect₀
  let h : ℕ := Fintype.card H.toLayeredGraph.Vert
  let C : ℝ := 2 * (h : ℝ) + 4 * (2 : ℝ) ^ (h + 2) * C₀ + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x y hxy => ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    have hz0 : zarankiewicz 0 y (doubleJoin H v₀) = 0 :=
      Nat.eq_zero_of_le_zero ((zarankiewicz_le_mul 0 y _).trans (by simp))
    rw [hz0, Nat.cast_zero]; positivity
  have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
  have hx1_r : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hx_pos : (0 : ℝ) < (x : ℝ) := by linarith
  have hxy_r : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  have hs_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hexp0 : 0 ≤ 1 - 1 / ((r : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one hs_pos]; linarith
  have hexp_ge1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) :=
    Real.one_le_rpow hx1_r hexp0
  have hsym_term : (x : ℝ) * (y : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) ≤
      (y : ℝ) * (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) := by
    have hy_pos : (0 : ℝ) < (y : ℝ) := lt_of_lt_of_le hx_pos hxy_r
    have hrw : ∀ t : ℝ, 0 < t → t ^ (1 - 1 / ((r : ℝ) + 1)) = t / t ^ (1 / ((r : ℝ) + 1)) := by
      intro t ht; rw [Real.rpow_sub ht, Real.rpow_one]
    rw [hrw y hy_pos, hrw x hx_pos, mul_div_assoc', mul_div_assoc', mul_comm (x : ℝ) (y : ℝ)]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact Real.rpow_le_rpow hx_pos.le hxy_r (by positivity)
  unfold zarankiewicz
  set S := { m : ℕ | ∃ G : BipGraph (Fin x) (Fin y),
    IsHFree (doubleJoin H v₀) G.toSimpleGraph ∧ G.edgeCount = m }
  have hne : S.Nonempty := by
    refine ⟨0, ⟨fun _ _ => False⟩, ⟨fun φ => ?_⟩, ?_⟩
    · have hadj : (doubleJoin H v₀).Adj (false, H.vVert v₀) (true, H.vVert v₀) :=
        Or.inr ⟨Bool.false_ne_true, rfl, rfl⟩
      have h' : (BipGraph.mk fun (_ : Fin x) (_ : Fin y) => False).toSimpleGraph.Adj
          (φ (false, H.vVert v₀)) (φ (true, H.vVert v₀)) := φ.toHom.map_rel' hadj
      cases h1 : φ (false, H.vVert v₀) <;> cases h2 : φ (true, H.vVert v₀) <;>
        rw [h1, h2] at h' <;> exact h'
    · simp [BipGraph.edgeCount]
  obtain ⟨G, hfree, hcard⟩ := Nat.sSup_mem hne (zarankiewicz_bddAbove x y _)
  rw [← hcard]
  let Eall := Finset.univ.filter fun p : Fin x × Fin y => G.adj p.1 p.2
  let EbadR := Finset.univ.filter fun p : Fin x × Fin y =>
    G.adj p.1 p.2 ∧ ¬ RightRobust H v₀ G p.2
  let EbadL := Finset.univ.filter fun q : Fin y × Fin x =>
    G.swap.adj q.1 q.2 ∧ ¬ RightRobust H v₀ G.swap q.2
  have hcover : Eall ⊆ EbadR ∪ EbadL.image Prod.swap := by
    rintro ⟨u, v⟩ hp
    simp only [Eall, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    by_cases hv : RightRobust H v₀ G v
    · by_cases hu : RightRobust H v₀ G.swap u
      · exfalso
        have hh1 : 1 ≤ h := Fintype.card_pos_iff.mpr ⟨H.vVert v₀⟩
        obtain ⟨φ₁, hφ₁v, hφ₁av⟩ := hv {Sum.inl u}
          (by rw [Finset.card_singleton]; exact hh1) (by simp)
        let S₂ : Finset (Fin y ⊕ Fin x) := Finset.univ.image fun z => (φ₁ z).swap
        have hS₂_card : S₂.card ≤ h := Finset.card_image_le.trans (by simp [h])
        have hS₂_not : Sum.inr u ∉ S₂ := by
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          intro z heq
          have : φ₁ z = Sum.inl u := by
            have := congrArg Sum.swap heq; simpa using this
          exact hφ₁av z (Finset.mem_singleton.mpr this)
        obtain ⟨φ₂, hφ₂u, hφ₂av⟩ := hu S₂ hS₂_card hS₂_not
        let Φ : Bool × H.toLayeredGraph.Vert → Fin x ⊕ Fin y
          | (false, z) => φ₁ z
          | (true, z) => (φ₂ z).swap
        have hΦ_inj : Function.Injective Φ := by
          rintro ⟨b₁, z₁⟩ ⟨b₂, z₂⟩ heq
          cases b₁ <;> cases b₂
          · exact Prod.ext rfl (φ₁.injective heq)
          · exfalso
            have : φ₂ z₂ ∈ S₂ := Finset.mem_image.mpr
              ⟨z₁, Finset.mem_univ _, by dsimp only [Φ] at heq; rw [heq]; simp⟩
            exact hφ₂av z₂ this
          · exfalso
            have : φ₂ z₁ ∈ S₂ := Finset.mem_image.mpr
              ⟨z₂, Finset.mem_univ _, by dsimp only [Φ] at heq; rw [← heq]; simp⟩
            exact hφ₂av z₁ this
          · exact Prod.ext rfl (φ₂.injective (sum_swap_inj heq))
        have hcopy : (doubleJoin H v₀).Copy G.toSimpleGraph :=
          ⟨⟨Φ, @fun p₁ p₂ hadj => by
            rcases p₁ with ⟨b₁, z₁⟩; rcases p₂ with ⟨b₂, z₂⟩
            rcases hadj with ⟨hb, hH⟩ | ⟨hb, h1, h2⟩
            · dsimp only at hb hH; subst hb
              cases b₁
              · exact φ₁.toHom.map_rel' hH
              · exact bipGraph_swap_adj (φ₂.toHom.map_rel' hH)
            · dsimp only at hb h1 h2; subst h1; subst h2
              cases b₁ <;> cases b₂
              · exact absurd rfl hb
              · simp only [Φ, hφ₁v, hφ₂u, Sum.swap_inr]; exact hp
              · simp only [Φ, hφ₁v, hφ₂u, Sum.swap_inr]; exact hp
              · exact absurd rfl hb⟩, hΦ_inj⟩
        exact hfree.false hcopy
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hu⟩, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hv⟩)
  have hedge_le : G.edgeCount ≤ EbadR.card + EbadL.card := by
    have hEall : G.edgeCount = Eall.card := by
      unfold BipGraph.edgeCount
      rw [← Set.ncard_coe_finset]
      congr 1; ext p; simp [Eall]
    rw [hEall]
    exact ((Finset.card_le_card hcover).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left Finset.card_image_le _)
  have hR := nonrobust_right_edges_le (by omega) H v₀ G hC₀.le hrect₀
  have hL := nonrobust_right_edges_le (by omega) H v₀ G.swap hC₀.le hrect₀
  have hcomb : (G.edgeCount : ℝ) ≤ (EbadR.card : ℝ) + (EbadL.card : ℝ) := by
    exact_mod_cast hedge_le
  have hy_le_main : (y : ℝ) ≤ (y : ℝ) * (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) := by nlinarith
  have hx_le_main : (x : ℝ) ≤ (y : ℝ) * (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) := by linarith
  have htwo_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (h + 2) := by positivity
  have hsum_bnd : C₀ * ((y : ℝ) * (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) +
      (x : ℝ) * (y : ℝ) ^ (1 - 1 / ((r : ℝ) + 1))) ≤
      2 * C₀ * ((y : ℝ) * (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1))) := by nlinarith
  have hpow_bnd : (2 : ℝ) ^ (h + 2) * (C₀ * ((y : ℝ) * (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) +
      (x : ℝ) * (y : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)))) ≤
      (2 : ℝ) ^ (h + 2) * (2 * C₀ * ((y : ℝ) * (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)))) :=
    mul_le_mul_of_nonneg_left hsum_bnd htwo_pos
  have hL' : (EbadL.card : ℝ) ≤ (h : ℝ) * (x : ℝ) + (2 : ℝ) ^ (h + 2) *
      (C₀ * ((y : ℝ) * (x : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) +
             (x : ℝ) * (y : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)))) := by
    simpa only [add_comm] using hL
  dsimp only [C]
  nlinarith

/-- Zarankiewicz upper bound for `doubleJoin H v₀` on `N × ⌊N^λ⌋` (`λ ≥ 1`). -/
theorem zarankiewicz_doubleJoin_upper (r : ℕ) (hr : 2 ≤ r)
    (H : StructureL_r r) (v₀ : Fin H.M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), 1 ≤ lam → ∀ N : ℕ,
      (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ) ≤
        C * (⌊(N : ℝ) ^ lam⌋₊ : ℝ) * (N : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) := by
  obtain ⟨C, hC, hrect⟩ := zarankiewicz_doubleJoin_upper_rect r hr H v₀
  refine ⟨C, hC, fun lam hlam N => hrect N _ ?_⟩
  rcases N with _ | N
  · exact Nat.zero_le _
  · refine Nat.le_floor ?_
    have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 hlam

private lemma layered_walk_parity_copy {d : ℕ} {V₁ V₂ : Type*} {H : LayeredGraph d}
    {G : BipGraph V₁ V₂} (φ : H.toSimpleGraph.Copy G.toSimpleGraph) :
    ∀ {u v : H.Vert}, H.toSimpleGraph.Walk u v →
      (u.1.val % 2 = 0 ↔ ∃ a, φ u = Sum.inl a) →
      (v.1.val % 2 = 0 ↔ ∃ a, φ v = Sum.inl a)
  | _, _, .nil, h => h
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ hadj q, hu => by
      refine layered_walk_parity_copy φ q ?_
      have hv := layered_adj_val hadj
      have hg : G.toSimpleGraph.Adj (φ u) (φ w) := φ.toHom.map_rel' hadj
      cases h1 : φ u <;> cases h2 : φ w <;> rw [h1, h2] at hg
      · exact hg.elim
      · have hu_even : u.1.val % 2 = 0 := hu.mpr ⟨_, h1⟩
        constructor
        · intro; omega
        · rintro ⟨_, h⟩; cases h
      · have hu_odd : u.1.val % 2 ≠ 0 := by
          intro he; obtain ⟨_, h⟩ := hu.mp he; rw [h1] at h; cases h
        constructor
        · intro; exact ⟨_, rfl⟩
        · intro; omega
      · exact hg.elim

private lemma logZ_bounds {W : Type*} (F : SimpleGraph W) {lam : ℝ} (hlam : 1 ≤ lam)
    (N : ℕ) (hN : 2 ≤ N) :
    0 ≤ Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ F : ℝ) ∧
      Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ F : ℝ) ≤ lam + 1 := by
  refine ⟨logb_nat_nonneg hN, logb_nat_le_rpow hN (by linarith) ?_⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h1 : (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ F : ℝ) ≤ (N : ℝ) * (⌊(N : ℝ) ^ lam⌋₊ : ℝ) := by
    exact_mod_cast zarankiewicz_le_mul N ⌊(N : ℝ) ^ lam⌋₊ F
  have h2 : (⌊(N : ℝ) ^ lam⌋₊ : ℝ) ≤ (N : ℝ) ^ lam := Nat.floor_le (by positivity)
  calc _ ≤ (N : ℝ) * (N : ℝ) ^ lam := h1.trans (mul_le_mul_of_nonneg_left h2 hN0.le)
    _ = (N : ℝ) ^ lam * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one, mul_comm]
    _ = (N : ℝ) ^ (lam + 1) := (Real.rpow_add hN0 lam 1).symm

/-- Corollary 7 (Section 3.5): Turán exponent supremum of `z(N, ⌊N^λ⌋; F)` over `D_{r, g}`
    forbidding both orientations. -/
theorem corollary_rectangle (r g : ℕ) (hr : 2 ≤ r) (hg : 3 ≤ g) (lam : ℝ) (hlam : 1 ≤ lam) :
    sSup { x : ℝ | ∃ (H : StructureL_r r) (v₀ : Fin H.M), IsInD r g H v₀ ∧
      x = Filter.liminf (fun N : ℕ =>
        Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ))
        Filter.atTop } = lam + 1 - 1 / ((r : ℝ) + 1) ∧
    sSup { x : ℝ | ∃ (H : StructureL_r r) (v₀ : Fin H.M), IsInD r g H v₀ ∧
      x = Filter.limsup (fun N : ℕ =>
        Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ))
        Filter.atTop } = lam + 1 - 1 / ((r : ℝ) + 1) := by
  set L : ℝ := lam + 1 - 1 / ((r : ℝ) + 1)
  have hL0 : 0 ≤ L := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
    have : 1 / ((r : ℝ) + 1) ≤ 1 := by rwa [div_le_one (by linarith)]
    linarith
  have hsup_le : ∀ (H : StructureL_r r) (v₀ : Fin H.M),
      Filter.limsup (fun N : ℕ =>
        Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ))
        Filter.atTop ≤ L := by
    intro H v₀
    obtain ⟨C, hC, hup⟩ := zarankiewicz_doubleJoin_upper r hr H v₀
    refine limsup_logb_le_of_bound (logZ_bounds (doubleJoin H v₀) hlam) hL0 (C := C) fun N => ?_
    rcases N with _ | N
    · have hz0 : zarankiewicz 0 ⌊((0 : ℕ) : ℝ) ^ lam⌋₊ (doubleJoin H v₀) = 0 :=
        Nat.eq_zero_of_le_zero ((zarankiewicz_le_mul 0 _ _).trans (by simp))
      rw [hz0, Nat.cast_zero]; positivity
    · have hN0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      calc (zarankiewicz (N + 1) ⌊((N + 1 : ℕ) : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ)
          ≤ C * (⌊((N + 1 : ℕ) : ℝ) ^ lam⌋₊ : ℝ) *
              ((N + 1 : ℕ) : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) := hup lam hlam (N + 1)
        _ ≤ C * (((N + 1 : ℕ) : ℝ) ^ lam) *
              ((N + 1 : ℕ) : ℝ) ^ (1 - 1 / ((r : ℝ) + 1)) := by
            have hfl : (⌊((N + 1 : ℕ) : ℝ) ^ lam⌋₊ : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ lam :=
              Nat.floor_le (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfl hC.le) (by positivity)
        _ = C * ((N + 1 : ℕ) : ℝ) ^ L := by
            rw [mul_assoc, ← Real.rpow_add hN0, ← add_sub_assoc]
  have hinf_le_sup : ∀ (H : StructureL_r r) (v₀ : Fin H.M),
      Filter.liminf (fun N : ℕ =>
        Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ))
        Filter.atTop ≤
      Filter.limsup (fun N : ℕ =>
        Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ))
        Filter.atTop := by
    intro H v₀
    obtain ⟨hge, hle, _, _⟩ := isBounded_of_bounds (logZ_bounds (doubleJoin H v₀) hlam)
    exact Filter.liminf_le_limsup hle hge
  have hex_close : ∀ ε : ℝ, 0 < ε → ∃ (H : StructureL_r r) (v₀ : Fin H.M), IsInD r g H v₀ ∧
      L - ε ≤ Filter.liminf (fun N : ℕ =>
        Real.logb (N : ℝ) (zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) : ℝ))
        Filter.atTop := by
    intro ε hε
    obtain ⟨_, hC⟩ := exists_lower_lr_for_rect r hr ε hε lam hlam
    obtain ⟨H, hM, _, hconn, hmin, _, hgirth, _, _, c, hc, N₀, hlow⟩ := hC g hg
    let v₀ : Fin H.M := ⟨0, by omega⟩
    refine ⟨H, v₀, ⟨hconn, hmin, hgirth⟩,
      le_liminf_logb_of_bound (logZ_bounds (doubleJoin H v₀) hlam) hc (N₀ := N₀) fun N hN => ?_⟩
    obtain ⟨G, hGe, hGno⟩ := hlow N hN
    have hsfree : IsHFree (doubleJoin H v₀) G.swap.toSimpleGraph := by
      refine ⟨fun φ => ?_⟩
      have hadj : (doubleJoin H v₀).Adj (false, H.vVert v₀) (true, H.vVert v₀) :=
        Or.inr ⟨Bool.false_ne_true, rfl, rfl⟩
      have hg : G.swap.toSimpleGraph.Adj (φ (false, H.vVert v₀)) (φ (true, H.vVert v₀)) :=
        φ.toHom.map_rel' hadj
      have hex_b : ∃ (b₀ : Bool) (a₀ : Fin N), φ (b₀, H.vVert v₀) = Sum.inl a₀ := by
        cases h1 : φ (false, H.vVert v₀) <;> cases h2 : φ (true, H.vVert v₀) <;>
          rw [h1, h2] at hg
        · exact hg.elim
        · exact ⟨false, _, h1⟩
        · exact ⟨true, _, h2⟩
        · exact hg.elim
      obtain ⟨b₀, a₀, hb₀⟩ := hex_b
      let ψ : H.toLayeredGraph.toSimpleGraph.Copy G.toSimpleGraph :=
        ⟨⟨fun u => (φ (b₀, u)).swap,
          fun h => bipGraph_swap_adj (φ.toHom.map_rel' (Or.inl ⟨rfl, h⟩))⟩,
          sum_swap_inj.comp fun _ _ h => (Prod.mk.inj (φ.injective h)).2⟩
      refine hGno ⟨ψ, fun u => ?_⟩
      have hv₀_par : ((H.vVert v₀).1.val % 2 = 0 ↔ ∃ a, ψ (H.vVert v₀) = Sum.inl a) := by
        have hψ : ψ (H.vVert v₀) = Sum.inr a₀ := by
          change (φ (b₀, H.vVert v₀)).swap = _; rw [hb₀]; rfl
        rw [hψ]; simp [StructureL_r.vVert]
      obtain ⟨w⟩ := hconn (H.vVert v₀) u
      have hu_par := layered_walk_parity_copy ψ w hv₀_par
      split_ifs with he
      · exact hu_par.mp he
      · cases hu : ψ u with
        | inl a => exact absurd (hu_par.mpr ⟨a, hu⟩) he
        | inr b => exact ⟨b, rfl⟩
    have hz_ge : G.edgeCount ≤ zarankiewicz N ⌊(N : ℝ) ^ lam⌋₊ (doubleJoin H v₀) := by
      rw [← bipGraph_swap_edgeCount G]
      exact le_csSup (zarankiewicz_bddAbove _ _ _) ⟨G.swap, hsfree, rfl⟩
    exact hGe.trans (by exact_mod_cast hz_ge)
  obtain ⟨H₀, v₀₀, hD₀, _⟩ := hex_close 1 one_pos
  constructor
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, H₀, v₀₀, hD₀, rfl⟩ ?_ ?_
    · rintro _ ⟨H, v₀, _, rfl⟩; exact (hinf_le_sup H v₀).trans (hsup_le H v₀)
    · intro w hw
      obtain ⟨H, v₀, hD, hlo⟩ := hex_close ((L - w) / 2) (by linarith)
      exact ⟨_, ⟨H, v₀, hD, rfl⟩, by linarith⟩
  · refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, H₀, v₀₀, hD₀, rfl⟩ ?_ ?_
    · rintro _ ⟨H, v₀, _, rfl⟩; exact hsup_le H v₀
    · intro w hw
      obtain ⟨H, v₀, hD, hlo⟩ := hex_close ((L - w) / 2) (by linarith)
      exact ⟨_, ⟨H, v₀, hD, rfl⟩, by linarith [hinf_le_sup H v₀]⟩

/-! ### 3. Complete subset towers `T_{r, d}(l)` (Section 5.1) -/

private noncomputable def towerEquiv (r n : ℕ) :
    { t : Finset (Fin n) // t ∈ Finset.powersetCard r Finset.univ } ≃ Fin (n.choose r) :=
  Finset.equivFinOfCardEq (by simp [Finset.card_powersetCard])

/-- Complete subset tower `T_{r, d}(l)`: layer `0` has `l` vertices, and layer `i + 1` has
    one vertex for every `r`-subset of layer `i`, adjacent precisely to that subset. -/
noncomputable def subsetTower (r d l : ℕ) : LayeredGraph d where
  sz i := towerSz r l i.val
  parents i w := ((towerEquiv r (towerSz r l i.val)).symm w).1

theorem subsetTower_sz (r d l : ℕ) (i : Fin (d + 1)) :
    (subsetTower r d l).sz i = towerSz r l i.val := rfl

theorem subsetTower_inClassExact (r d l : ℕ) : (subsetTower r d l).InClassExact r :=
  fun i w => (Finset.mem_powersetCard.mp ((towerEquiv r (towerSz r l i.val)).symm w).2).2

private lemma subsetTower_parents_inj (r d l : ℕ) (i : Fin d) :
    Function.Injective ((subsetTower r d l).parents i) := by
  intro w₁ w₂ heq
  exact (towerEquiv r (towerSz r l i.val)).symm.injective (Subtype.ext heq)

private noncomputable def subsetTowerEmbedStep {r d l : ℕ} (H : LayeredGraph d)
    (hExact : H.InClassExact r) (hpinj : ∀ i : Fin d, Function.Injective (H.parents i))
    (hl : H.sz 0 ≤ l) :
    ∀ (k : ℕ) (hk : k ≤ d), Fin (H.sz ⟨k, by omega⟩) ↪ Fin (towerSz r l k)
  | 0, _ => Fin.castLEEmb hl
  | k + 1, hk =>
    let fprev := subsetTowerEmbedStep H hExact hpinj hl k (by omega)
    let i : Fin d := ⟨k, by omega⟩
    { toFun := fun w =>
        Fin.cast rfl (towerEquiv r (towerSz r l k)
          ⟨(H.parents i w).image fprev,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              (Finset.card_image_of_injective _ fprev.injective).trans (hExact i w)⟩⟩)
      inj' := fun w₁ w₂ heq => by
        have h0 := Fin.cast_injective _ heq
        have h1 := congrArg Subtype.val ((towerEquiv r (towerSz r l k)).injective h0)
        exact hpinj i (Finset.image_injective fprev.injective h1) }

private lemma embed_in_subsetTower_of_parents_inj {r d l : ℕ} (H : LayeredGraph d)
    (hExact : H.InClassExact r) (hpinj : ∀ i : Fin d, Function.Injective (H.parents i))
    (hl : H.sz 0 ≤ l) :
    Nonempty (H.toSimpleGraph.Copy (subsetTower r d l).toSimpleGraph) := by
  let f := subsetTowerEmbedStep H hExact hpinj hl
  refine ⟨⟨⟨fun ⟨i, x⟩ => ⟨i, f i.val (by omega) x⟩, ?_⟩, ?_⟩⟩
  · have hstep : ∀ (m : Fin d) (x : Fin (H.sz m.castSucc)) (y : Fin (H.sz m.succ)),
        x ∈ H.parents m y →
        f m.castSucc.val (by omega) x ∈
          (subsetTower r d l).parents m (f m.succ.val (by omega) y) := by
      rintro ⟨k, hk⟩ x y hx
      change f k (by omega) x ∈
        ((towerEquiv r (towerSz r l k)).symm
          (towerEquiv r (towerSz r l k)
            ⟨(H.parents ⟨k, hk⟩ y).image (f k (by omega)),
              Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                (Finset.card_image_of_injective _ (f k (by omega)).injective).trans
                  (hExact ⟨k, hk⟩ y)⟩⟩)).1
      rw [Equiv.symm_apply_apply]
      exact Finset.mem_image_of_mem _ hx
    rintro ⟨i, x⟩ ⟨j, y⟩ (⟨m, hi, hj, hmem⟩ | ⟨m, hi, hj, hmem⟩)
    · subst hi; subst hj
      exact Or.inl ⟨m, rfl, rfl, hstep m x y hmem⟩
    · subst hi; subst hj
      exact Or.inr ⟨m, rfl, rfl, hstep m y x hmem⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ heq
    change (⟨i, f i.val (by omega) x⟩ : (subsetTower r d l).Vert) = ⟨j, f j.val (by omega) y⟩ at heq
    have hij : i = j := congrArg Sigma.fst heq
    subst hij
    exact congrArg (Sigma.mk i) ((f i.val (by omega)).injective (eq_of_heq (Sigma.mk.inj heq).2))

/-- Monotonicity of `T_{r, d}(l)` in the initial layer size `l`. -/
theorem subsetTower_mono (r d l₁ l₂ : ℕ) (hl : l₁ ≤ l₂) :
    Nonempty ((subsetTower r d l₁).toSimpleGraph.Copy (subsetTower r d l₂).toSimpleGraph) :=
  embed_in_subsetTower_of_parents_inj (subsetTower r d l₁)
    (subsetTower_inClassExact r d l₁) (subsetTower_parents_inj r d l₁) hl

/-- Any `H` with exact `r ≥ 2` parents per noninitial vertex and girth at least `5` embeds
    into `T_{r, d}(l)` whenever `H.sz 0 ≤ l`. -/
theorem embed_in_subsetTower {r d l : ℕ} (hr : 2 ≤ r) (H : LayeredGraph d)
    (hExact : H.InClassExact r) (hGirth : GirthAtLeast H.toSimpleGraph 5)
    (hl : H.sz 0 ≤ l) :
    Nonempty (H.toSimpleGraph.Copy (subsetTower r d l).toSimpleGraph) := by
  refine embed_in_subsetTower_of_parents_inj H hExact (fun i w₁ w₂ heq => ?_) hl
  by_contra hne
  have hcard : 1 < (H.parents i w₁).card := by rw [hExact i w₁]; omega
  obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp hcard
  have h1 : H.toSimpleGraph.Adj ⟨i.castSucc, p₁⟩ ⟨i.succ, w₁⟩ := Or.inl ⟨i, rfl, rfl, hp₁⟩
  have h2 : H.toSimpleGraph.Adj ⟨i.succ, w₁⟩ ⟨i.castSucc, p₂⟩ := Or.inr ⟨i, rfl, rfl, hp₂⟩
  have h3 : H.toSimpleGraph.Adj ⟨i.castSucc, p₂⟩ ⟨i.succ, w₂⟩ :=
    Or.inl ⟨i, rfl, rfl, heq ▸ hp₂⟩
  have h4 : H.toSimpleGraph.Adj ⟨i.succ, w₂⟩ ⟨i.castSucc, p₁⟩ :=
    Or.inr ⟨i, rfl, rfl, heq ▸ hp₁⟩
  have hcyc := isCycle_four h1 h2 h3 h4
    (fun h => hpne (by simpa using h)) (fun h => hne (by simpa using h))
  have h5 := hGirth _ hcyc
  simp at h5

private lemma subsetTower_depth_mono (r d₁ d₂ l : ℕ) (hd : d₁ ≤ d₂) :
    Nonempty ((subsetTower r d₁ l).toSimpleGraph.Copy (subsetTower r d₂ l).toSimpleGraph) := by
  refine ⟨⟨⟨fun ⟨i, x⟩ => ⟨Fin.castLE (by omega) i, x⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ (⟨m, hi, hj, hmem⟩ | ⟨m, hi, hj, hmem⟩)
    · subst hi; subst hj
      exact Or.inl ⟨Fin.castLE hd m, rfl, rfl, hmem⟩
    · subst hi; subst hj
      exact Or.inr ⟨Fin.castLE hd m, rfl, rfl, hmem⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ heq
    change (⟨Fin.castLE (by omega) i, x⟩ : (subsetTower r d₂ l).Vert) =
      ⟨Fin.castLE (by omega) j, y⟩ at heq
    have hij : i = j := Fin.ext (by simpa using congrArg (fun t => t.1.val) heq)
    subst hij
    exact congrArg (Sigma.mk i) (eq_of_heq (Sigma.mk.inj heq).2)

private lemma liminf_logEx_mono_copy {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h : Nonempty (H₁.Copy H₂)) :
    Filter.liminf (fun n : ℕ => logEx n H₁) Filter.atTop ≤
      Filter.liminf (fun n : ℕ => logEx n H₂) Filter.atTop := by
  obtain ⟨hbd1, _, _, _⟩ := isBounded_of_bounds (logEx_bounds H₁)
  obtain ⟨_, _, hcob2, _⟩ := isBounded_of_bounds (logEx_bounds H₂)
  refine Filter.liminf_le_liminf ?_ hbd1 hcob2
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact logb_nat_mono hn (extremalNumber_mono_copy h n)

private lemma limsup_logEx_mono_copy {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h : Nonempty (H₁.Copy H₂)) :
    Filter.limsup (fun n : ℕ => logEx n H₁) Filter.atTop ≤
      Filter.limsup (fun n : ℕ => logEx n H₂) Filter.atTop := by
  obtain ⟨_, _, _, hcob1⟩ := isBounded_of_bounds (logEx_bounds H₁)
  obtain ⟨_, hbd2, _, _⟩ := isBounded_of_bounds (logEx_bounds H₂)
  refine Filter.limsup_le_limsup ?_ hcob1 hbd2
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact logb_nat_mono hn (extremalNumber_mono_copy h n)

/-- Limiting Turán exponent of three-layer complete subset towers `T_{r, 2}(l)`. -/
theorem subset_towers (r : ℕ) (hr : 2 ≤ r) :
    Filter.Tendsto
      (fun l : ℕ => Filter.liminf (fun n : ℕ => logEx n (subsetTower r 2 l).toSimpleGraph)
        Filter.atTop)
      Filter.atTop (nhds (2 - 1 / ((r : ℝ) + 1))) ∧
    Filter.Tendsto
      (fun l : ℕ => Filter.limsup (fun n : ℕ => logEx n (subsetTower r 2 l).toSimpleGraph)
        Filter.atTop)
      Filter.atTop (nhds (2 - 1 / ((r : ℝ) + 1))) := by
  set L : ℝ := 2 - 1 / ((r : ℝ) + 1)
  have hL0 : 0 ≤ L := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ r + 1)
    have : 1 / ((r : ℝ) + 1) ≤ 1 := by rwa [div_le_one (by linarith)]
    linarith
  have hsup_le : ∀ l : ℕ,
      Filter.limsup (fun n : ℕ => logEx n (subsetTower r 2 l).toSimpleGraph) Filter.atTop ≤ L := by
    intro l
    obtain ⟨C, _, hup⟩ := (theorem_upper r hr).1 (subsetTower r 2 l)
      (fun i w => (subsetTower_inClassExact r 2 l i w).le)
    exact limsup_logb_le_of_bound (logEx_bounds _) hL0 hup
  have hinf_le_sup : ∀ l : ℕ,
      Filter.liminf (fun n : ℕ => logEx n (subsetTower r 2 l).toSimpleGraph) Filter.atTop ≤
        Filter.limsup (fun n : ℕ => logEx n (subsetTower r 2 l).toSimpleGraph) Filter.atTop := by
    intro l
    obtain ⟨hge, hle, _, _⟩ := isBounded_of_bounds (logEx_bounds (subsetTower r 2 l).toSimpleGraph)
    exact Filter.liminf_le_limsup hle hge
  have hclose : ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l →
      L - ε / 2 ≤
        Filter.liminf (fun n : ℕ => logEx n (subsetTower r 2 l).toSimpleGraph) Filter.atTop := by
    intro ε hε
    obtain ⟨_, hC⟩ := theorem_lower r hr (ε / 2) (by linarith)
    obtain ⟨H, hexact, _, _, _, hgirth, _, _, c, hc, _, hlow⟩ := hC 5 (by omega)
    refine ⟨H.sz 0, fun l hl => ?_⟩
    have hHlo := le_liminf_logb_of_bound (logEx_bounds H.toSimpleGraph) hc hlow
    exact hHlo.trans (liminf_logEx_mono_copy (embed_in_subsetTower hr H hexact hgirth hl))
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨l₀, hl₀⟩ := hclose ε hε
    refine ⟨l₀, fun l hl => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := hl₀ l hl
    have h2 := (hinf_le_sup l).trans (hsup_le l)
    constructor <;> linarith
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨l₀, hl₀⟩ := hclose ε hε
    refine ⟨l₀, fun l hl => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 := (hl₀ l hl).trans (hinf_le_sup l)
    have h2 := hsup_le l
    constructor <;> linarith

/-- Higher-depth subset towers `T_{r, d}(l)` (`d ≥ 3`) have monotone limits lying in
    `[2 - 1 / (r + 1), 2 - 1 / (r + 2)]`. -/
theorem subset_towers_high_depth (r d : ℕ) (hr : 2 ≤ r) (hd : 3 ≤ d) :
    (∃ L_inf : ℝ,
      2 - 1 / ((r : ℝ) + 1) ≤ L_inf ∧ L_inf ≤ 2 - 1 / ((r : ℝ) + 2) ∧
      Filter.Tendsto
        (fun l : ℕ => Filter.liminf (fun n : ℕ => logEx n (subsetTower r d l).toSimpleGraph)
          Filter.atTop)
        Filter.atTop (nhds L_inf)) ∧
    (∃ L_sup : ℝ,
      2 - 1 / ((r : ℝ) + 1) ≤ L_sup ∧ L_sup ≤ 2 - 1 / ((r : ℝ) + 2) ∧
      Filter.Tendsto
        (fun l : ℕ => Filter.limsup (fun n : ℕ => logEx n (subsetTower r d l).toSimpleGraph)
          Filter.atTop)
        Filter.atTop (nhds L_sup)) ∧
    (∀ l : ℕ,
      Filter.liminf (fun n : ℕ => logEx n (subsetTower r d l).toSimpleGraph) Filter.atTop ≤
        2 - 1 / ((r : ℝ) + 2) ∧
      Filter.limsup (fun n : ℕ => logEx n (subsetTower r d l).toSimpleGraph) Filter.atTop ≤
        2 - 1 / ((r : ℝ) + 2)) := by
  set U : ℝ := 2 - 1 / ((r : ℝ) + 2)
  have hU0 : 0 ≤ U := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 2 := by exact_mod_cast (by omega : 1 ≤ r + 2)
    have : 1 / ((r : ℝ) + 2) ≤ 1 := by rwa [div_le_one (by linarith)]
    linarith
  have hall : ∀ l : ℕ,
      Filter.liminf (fun n : ℕ => logEx n (subsetTower r d l).toSimpleGraph) Filter.atTop ≤ U ∧
      Filter.limsup (fun n : ℕ => logEx n (subsetTower r d l).toSimpleGraph) Filter.atTop ≤ U := by
    intro l
    obtain ⟨C, _, hup⟩ := (theorem_upper r hr).2 d hd (subsetTower r d l)
      (fun i w => (subsetTower_inClassExact r d l i w).le)
    have hsup := limsup_logb_le_of_bound (logEx_bounds _) hU0 hup
    obtain ⟨hge, hle, _, _⟩ := isBounded_of_bounds (logEx_bounds (subsetTower r d l).toSimpleGraph)
    exact ⟨(Filter.liminf_le_limsup hle hge).trans hsup, hsup⟩
  let fi : ℕ → ℝ := fun l =>
    Filter.liminf (fun n : ℕ => logEx n (subsetTower r d l).toSimpleGraph) Filter.atTop
  let fs : ℕ → ℝ := fun l =>
    Filter.limsup (fun n : ℕ => logEx n (subsetTower r d l).toSimpleGraph) Filter.atTop
  have hfi_mono : Monotone fi := fun _ _ h => liminf_logEx_mono_copy (subsetTower_mono r d _ _ h)
  have hfs_mono : Monotone fs := fun _ _ h => limsup_logEx_mono_copy (subsetTower_mono r d _ _ h)
  have hfi_bdd : BddAbove (Set.range fi) := ⟨U, by rintro _ ⟨l, rfl⟩; exact (hall l).1⟩
  have hfs_bdd : BddAbove (Set.range fs) := ⟨U, by rintro _ ⟨l, rfl⟩; exact (hall l).2⟩
  have hfi_t := tendsto_atTop_ciSup hfi_mono hfi_bdd
  have hfs_t := tendsto_atTop_ciSup hfs_mono hfs_bdd
  obtain ⟨ht2i, ht2s⟩ := subset_towers r hr
  refine ⟨⟨⨆ l, fi l, ?_, ciSup_le fun l => (hall l).1, hfi_t⟩,
    ⟨⨆ l, fs l, ?_, ciSup_le fun l => (hall l).2, hfs_t⟩, hall⟩
  · exact le_of_tendsto_of_tendsto ht2i hfi_t
      (Filter.Eventually.of_forall fun l => liminf_logEx_mono_copy (subsetTower_depth_mono r 2 d l (by omega)))
  · exact le_of_tendsto_of_tendsto ht2s hfs_t
      (Filter.Eventually.of_forall fun l => limsup_logEx_mono_copy (subsetTower_depth_mono r 2 d l (by omega)))

/-! ### 4. Obstruction to blown-up tree block decompositions (Section 5.1) -/

/-- A rooted tree block decomposition of `G` with parent-attachment cap `r'`
    (obtained by contracting each block of a Grzesik–Janzer–Nagy `(r', t)`-blown-up tree). -/
def HasTreeBlockDecomp {V ι : Type*} (G : SimpleGraph V) (T : SimpleGraph ι)
    (r' : ℕ) (root : ι) (block : V → ι) : Prop :=
  T.IsTree ∧
    (∀ u v : V, G.Adj u v → T.Adj (block u) (block v)) ∧
    (∀ b p : ι, T.Adj b p → T.dist p root < T.dist b root →
      { u : V | block u = p ∧ ∃ v : V, block v = b ∧ G.Adj u v }.ncard ≤ r')

theorem subsetTower_two_inClass (r l : ℕ) (hr : 2 ≤ r) : (subsetTower 2 2 l).InClass r :=
  fun i w => (subsetTower_inClassExact 2 2 l i w).le.trans hr

private lemma tree_path_length_eq_dist {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
    {u v : ι} (p : T.Path u v) : p.1.length = T.dist u v := by
  obtain ⟨w, hw⟩ := (hT.connected u v).exists_walk_length_eq_dist
  let q : T.Path u v := ⟨w.bypass, w.bypass_isPath⟩
  have heq : p = q := (hT.isAcyclic.subsingleton_path u v).elim p q
  have h1 : p.1.length ≤ T.dist u v := by
    rw [heq, ← hw]; exact w.length_bypass_le_length
  exact le_antisymm h1 (T.dist_le p.1)

private lemma tree_adj_dist {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree) (root : ι)
    {a b : ι} (hab : T.Adj a b) :
    T.dist b root + 1 = T.dist a root ∨ T.dist a root + 1 = T.dist b root := by
  let wa := (hT.connected a root).some
  let wb := (hT.connected b root).some
  let pa : T.Path a root := ⟨wa.bypass, wa.bypass_isPath⟩
  let pb : T.Path b root := ⟨wb.bypass, wb.bypass_isPath⟩
  have hpa : pa.1.length = T.dist a root := tree_path_length_eq_dist hT pa
  have hpb : pb.1.length = T.dist b root := tree_path_length_eq_dist hT pb
  by_cases ha : a ∈ pb.1.support
  · have hnot : b ∉ pa.1.support := by
      intro hb
      have h1 : T.dist a root ≤ T.dist b root := by
        let hdrop := pb.1.dropUntil a ha
        calc T.dist a root ≤ hdrop.length := T.dist_le hdrop
          _ ≤ pb.1.length := SimpleGraph.Walk.length_dropUntil_le_length pb.1 ha
          _ = T.dist b root := hpb
      have h2 : T.dist b root ≤ T.dist a root := by
        let hdrop := pa.1.dropUntil b hb
        calc T.dist b root ≤ hdrop.length := T.dist_le hdrop
          _ ≤ pa.1.length := SimpleGraph.Walk.length_dropUntil_le_length pa.1 hb
          _ = T.dist a root := hpa
      have hsub : pb.1.length = (pb.1.takeUntil a ha).length + (pb.1.dropUntil a ha).length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      have hdrop_ge : T.dist a root ≤ (pb.1.dropUntil a ha).length := T.dist_le _
      have hba : b = a := by
        cases htk : pb.1.takeUntil a ha with
        | nil => rfl
        | cons _ _ => rw [htk] at hsub; simp at hsub; omega
      exact T.ne_of_adj hab hba.symm
    let q : T.Path b root := ⟨.cons hab.symm pa.1, SimpleGraph.Walk.IsPath.cons pa.2 hnot⟩
    have hq := tree_path_length_eq_dist hT q
    simp [q, hpa] at hq
    exact Or.inr hq
  · let q : T.Path a root := ⟨.cons hab pb.1, SimpleGraph.Walk.IsPath.cons pb.2 ha⟩
    have hq := tree_path_length_eq_dist hT q
    simp [q, hpb] at hq
    exact Or.inl hq

private lemma tree_parent_unique {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree) (root : ι)
    {b p₁ p₂ : ι} (h1 : T.Adj b p₁) (hd1 : T.dist p₁ root < T.dist b root)
    (h2 : T.Adj b p₂) (hd2 : T.dist p₂ root < T.dist b root) : p₁ = p₂ := by
  let w₁ := (hT.connected p₁ root).some
  let w₂ := (hT.connected p₂ root).some
  let q₁ : T.Path p₁ root := ⟨w₁.bypass, w₁.bypass_isPath⟩
  let q₂ : T.Path p₂ root := ⟨w₂.bypass, w₂.bypass_isPath⟩
  have hnot1 : b ∉ q₁.1.support := fun hb => by
    have hle : T.dist b root ≤ q₁.1.length :=
      (T.dist_le (q₁.1.dropUntil b hb)).trans (SimpleGraph.Walk.length_dropUntil_le_length q₁.1 hb)
    rw [tree_path_length_eq_dist hT q₁] at hle; omega
  have hnot2 : b ∉ q₂.1.support := fun hb => by
    have hle : T.dist b root ≤ q₂.1.length :=
      (T.dist_le (q₂.1.dropUntil b hb)).trans (SimpleGraph.Walk.length_dropUntil_le_length q₂.1 hb)
    rw [tree_path_length_eq_dist hT q₂] at hle; omega
  let r₁ : T.Path b root := ⟨.cons h1 q₁.1, SimpleGraph.Walk.IsPath.cons q₁.2 hnot1⟩
  let r₂ : T.Path b root := ⟨.cons h2 q₂.1, SimpleGraph.Walk.IsPath.cons q₂.2 hnot2⟩
  have heq : SimpleGraph.Walk.cons h1 q₁.1 = SimpleGraph.Walk.cons h2 q₂.1 :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path b root).elim r₁ r₂)
  cases heq
  rfl

private lemma tree_common_nbr_unique {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
    {a b c₁ c₂ : ι} (hab : a ≠ b) (h1a : T.Adj a c₁) (h1b : T.Adj b c₁)
    (h2a : T.Adj a c₂) (h2b : T.Adj b c₂) : c₁ = c₂ := by
  by_contra hc
  exact hT.isAcyclic _ (isCycle_four h1a h1b.symm h2b h2a.symm hab hc)

private lemma tree_no_triangle {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree) (root : ι)
    {a b c : ι} (hab : T.Adj a b) (hbc : T.Adj b c) (hca : T.Adj c a) : False := by
  rcases tree_adj_dist hT root hab with h1 | h1 <;>
    rcases tree_adj_dist hT root hbc with h2 | h2 <;>
    rcases tree_adj_dist hT root hca with h3 | h3 <;> omega

private lemma tree_pairwise_common_nbr_star {ι : Type*} {T : SimpleGraph ι} (hT : T.IsTree)
    (root : ι) {S : Set ι}
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ c : ι, T.Adj x c ∧ T.Adj y c)
    (h2 : ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂) :
    ∃ c : ι, ∀ x ∈ S, T.Adj x c := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := h2
  obtain ⟨c, hcx₁, hcx₂⟩ := hpair x₁ hx₁ x₂ hx₂ hx12
  refine ⟨c, fun x hx => ?_⟩
  by_cases h1 : x = x₁
  · rwa [h1]
  by_cases h2 : x = x₂
  · rwa [h2]
  obtain ⟨c₁, hc1x, hc1x1⟩ := hpair x hx x₁ hx₁ h1
  obtain ⟨c₂, hc2x, hc2x2⟩ := hpair x hx x₂ hx₂ h2
  by_cases hcc1 : c₁ = c
  · rwa [← hcc1]
  by_cases hcc2 : c₂ = c
  · rwa [← hcc2]
  exfalso
  by_cases hc12 : c₁ = c₂
  · exact hcc1 (tree_common_nbr_unique hT hx12 hc1x1 (hc12 ▸ hc2x2) hcx₁ hcx₂)
  have hxc : x ≠ c := fun h => tree_no_triangle hT root hc1x hc1x1.symm (h ▸ hcx₁)
  have hx1c2 : x₁ ≠ c₂ := fun h => tree_no_triangle hT root (h ▸ hc2x2.symm) hcx₂ hcx₁.symm
  have hx2c1 : x₂ ≠ c₁ := fun h => tree_no_triangle hT root (h ▸ hc1x1.symm) hcx₁ hcx₂.symm
  have hnd : [x, c₂, x₂, c, x₁, c₁].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨T.ne_of_adj hc2x, h2, hxc, h1, T.ne_of_adj hc1x⟩,
      ⟨(T.ne_of_adj hc2x2).symm, hcc2, Ne.symm hx1c2, Ne.symm hc12⟩,
      ⟨T.ne_of_adj hcx₂, Ne.symm hx12, hx2c1⟩,
      ⟨(T.ne_of_adj hcx₁).symm, Ne.symm hcc1⟩,
      ⟨T.ne_of_adj hc1x1, not_false⟩⟩
  exact hT.isAcyclic _ (isCycle_six hc1x.symm hc2x hc2x2.symm hcx₂ hcx₁.symm hc1x1 hnd)

private noncomputable def pairVert {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin (n.choose 2) :=
  towerEquiv 2 n ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩⟩

private lemma pairVert_mem_parents {l : ℕ} (i : Fin 2)
    (a b : Fin (towerSz 2 l i.val)) (hab : a ≠ b) :
    a ∈ (subsetTower 2 2 l).parents i (pairVert a b hab) ∧
      b ∈ (subsetTower 2 2 l).parents i (pairVert a b hab) := by
  dsimp only [subsetTower, pairVert]
  rw [Equiv.symm_apply_apply]
  exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

private lemma pairVert_inj_right {n : ℕ} {a b₁ b₂ : Fin n} (h1 : a ≠ b₁) (h2 : a ≠ b₂)
    (heq : pairVert a b₁ h1 = pairVert a b₂ h2) : b₁ = b₂ := by
  have hs : ({a, b₁} : Finset (Fin n)) = {a, b₂} :=
    congrArg Subtype.val ((towerEquiv 2 n).injective heq)
  have hb₁ : b₁ ∈ ({a, b₂} : Finset (Fin n)) := hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb₁
  rcases hb₁ with rfl | h
  · exact absurd rfl h1
  · exact h

/-- For every `r' ≥ 2` and `l > 2 * r' + 2`, `T_{2, 2}(l)` does not embed into any finite graph
    having a rooted tree block decomposition with parent-attachment cap `r'`. -/
theorem tower_obstruction (r' l : ℕ) (_hr' : 2 ≤ r') (hl : 2 * r' + 2 < l)
    {V ι : Type*} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (T : SimpleGraph ι) (root : ι) (block : V → ι)
    (hD : HasTreeBlockDecomp G T r' root block) :
    IsEmpty ((subsetTower 2 2 l).toSimpleGraph.Copy G) := by
  obtain ⟨hT, hblock_adj, hcap⟩ := hD
  refine ⟨fun φ => ?_⟩
  let T2 := subsetTower 2 2 l
  let f : T2.Vert → ι := fun u => block (φ u)
  let mv : Fin (towerSz 2 l 1) → T2.Vert := fun m => ⟨1, m⟩
  let iv : Fin l → T2.Vert := fun i => ⟨0, i⟩
  have hf_adj : ∀ u v : T2.Vert, T2.toSimpleGraph.Adj u v → T.Adj (f u) (f v) :=
    fun u v h => hblock_adj _ _ (φ.toHom.map_rel' h)
  have hQ_ex : ∃ Q : ι, (Finset.univ.filter fun m : Fin (towerSz 2 l 1) => f (mv m) ≠ Q).card ≤ r' := by
    by_cases hconst : ∀ m₁ m₂ : Fin (towerSz 2 l 1), f (mv m₁) = f (mv m₂)
    · have hl2 : 0 < towerSz 2 l 1 := by
        simp only [towerSz, Nat.choose_two_right]
        have hl3 : 2 ≤ l - 1 := by omega
        have : 2 ≤ l * (l - 1) := by nlinarith
        omega
      refine ⟨f (mv ⟨0, hl2⟩), ?_⟩
      have hemp : (Finset.univ.filter fun m : Fin (towerSz 2 l 1) =>
          f (mv m) ≠ f (mv ⟨0, hl2⟩)) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_not]
        exact hconst m ⟨0, hl2⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le r'
    · push Not at hconst
      obtain ⟨m₁, m₂, hm12⟩ := hconst
      have hpair : ∀ x ∈ Set.range (fun m => f (mv m)), ∀ y ∈ Set.range (fun m => f (mv m)),
          x ≠ y → ∃ c : ι, T.Adj x c ∧ T.Adj y c := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
        have hab : a ≠ b := fun h => hne (by rw [h])
        let w : T2.Vert := ⟨2, pairVert a b hab⟩
        obtain ⟨ha, hb⟩ := pairVert_mem_parents (l := l) 1 a b hab
        exact ⟨f w, hf_adj _ _ (Or.inl ⟨1, rfl, rfl, ha⟩), hf_adj _ _ (Or.inl ⟨1, rfl, rfl, hb⟩)⟩
      obtain ⟨c, hc⟩ := tree_pairwise_common_nbr_star hT root hpair
        ⟨_, ⟨m₁, rfl⟩, _, ⟨m₂, rfl⟩, hm12⟩
      by_cases hchild : ∃ m₀ : Fin (towerSz 2 l 1), T.dist c root < T.dist (f (mv m₀)) root
      · obtain ⟨m₀, hm₀⟩ := hchild
        refine ⟨f (mv m₀), ?_⟩
        rw [← Set.ncard_coe_finset]
        let g : Fin (towerSz 2 l 1) → V := fun m =>
          if hne : m₀ ≠ m then φ ⟨2, pairVert m₀ m hne⟩ else φ (mv m₀)
        refine (Set.ncard_le_ncard_of_injOn g (t := { u : V | block u = c ∧
            ∃ v : V, block v = f (mv m₀) ∧ G.Adj u v }) ?_ ?_ (Set.toFinite _)).trans
          (hcap (f (mv m₀)) c (hc _ ⟨m₀, rfl⟩) hm₀)
        · intro m hm
          have hne_b : f (mv m) ≠ f (mv m₀) := (Finset.mem_filter.mp hm).2
          have hne : m₀ ≠ m := fun h => hne_b (by rw [h])
          obtain ⟨ha, hb⟩ := pairVert_mem_parents (l := l) 1 m₀ m hne
          have hadj0 : T2.toSimpleGraph.Adj (mv m₀) ⟨2, pairVert m₀ m hne⟩ :=
            Or.inl ⟨1, rfl, rfl, ha⟩
          have hadjm : T2.toSimpleGraph.Adj (mv m) ⟨2, pairVert m₀ m hne⟩ :=
            Or.inl ⟨1, rfl, rfl, hb⟩
          have hfc : block (φ ⟨2, pairVert m₀ m hne⟩) = c :=
            tree_common_nbr_unique hT hne_b.symm (hf_adj _ _ hadj0) (hf_adj _ _ hadjm)
              (hc _ ⟨m₀, rfl⟩) (hc _ ⟨m, rfl⟩)
          have hgm : g m = φ ⟨2, pairVert m₀ m hne⟩ := dite_of_pos hne
          rw [hgm]
          exact ⟨hfc, φ (mv m₀), rfl, (φ.toHom.map_rel' hadj0).symm⟩
        · intro a ha b hb heq
          have hnea : m₀ ≠ a := fun h => (Finset.mem_filter.mp ha).2 (by rw [h])
          have hneb : m₀ ≠ b := fun h => (Finset.mem_filter.mp hb).2 (by rw [h])
          have hga : g a = φ ⟨2, pairVert m₀ a hnea⟩ := dite_of_pos hnea
          have hgb : g b = φ ⟨2, pairVert m₀ b hneb⟩ := dite_of_pos hneb
          rw [hga, hgb] at heq
          exact pairVert_inj_right hnea hneb (eq_of_heq (Sigma.mk.inj (φ.injective heq)).2)
      · exfalso
        push Not at hchild
        have hall_lt : ∀ m : Fin (towerSz 2 l 1), T.dist (f (mv m)) root < T.dist c root := by
          intro m
          have hcm : T.dist (f (mv m)) root ≤ T.dist c root := hchild m
          rcases tree_adj_dist hT root (show T.Adj (f (mv m)) c from hc _ ⟨m, rfl⟩) with h | h <;>
            omega
        exact hm12 (tree_parent_unique hT root (hc _ ⟨m₁, rfl⟩).symm (hall_lt m₁)
          (hc _ ⟨m₂, rfl⟩).symm (hall_lt m₂))
  obtain ⟨Q, hQ⟩ := hQ_ex
  have hinit : ∀ i : Fin l, T.Adj Q (f (iv i)) ∧ T.dist (f (iv i)) root < T.dist Q root ∧
      ∃ v : V, block v = Q ∧ G.Adj (φ (iv i)) v := by
    intro i
    let good : Finset (Fin l) := Finset.univ.filter fun j =>
      ∃ hne : i ≠ j, f (mv (pairVert i j hne)) = Q
    let bad : Finset (Fin l) := Finset.univ.filter fun j =>
      ∃ hne : i ≠ j, f (mv (pairVert i j hne)) ≠ Q
    have hbad_le : bad.card ≤ r' := by
      have hd_ne : i ≠ ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩ := by
        intro h
        have hv : i.val = (i.val + 1) % l := congrArg Fin.val h
        by_cases hlt : i.val + 1 < l
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have heql : i.val + 1 = l := by omega
          rw [heql, Nat.mod_self] at hv; omega
      let g : Fin l → Fin (towerSz 2 l 1) := fun j =>
        if hne : i ≠ j then pairVert i j hne
        else pairVert i ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩ hd_ne
      exact (Finset.card_le_card_of_injOn g
        (fun j hj => by
          obtain ⟨hne, hneQ⟩ := (Finset.mem_filter.mp hj).2
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hgj : g j = pairVert i j hne := dite_of_pos hne
          rw [hgj]; exact hneQ)
        (fun j₁ hj₁ j₂ hj₂ heq => by
          obtain ⟨h1, _⟩ := (Finset.mem_filter.mp hj₁).2
          obtain ⟨h2, _⟩ := (Finset.mem_filter.mp hj₂).2
          have hg1 : g j₁ = pairVert i j₁ h1 := dite_of_pos h1
          have hg2 : g j₂ = pairVert i j₂ h2 := dite_of_pos h2
          rw [hg1, hg2] at heq
          exact pairVert_inj_right h1 h2 heq)).trans hQ
    have hcover : (Finset.univ.erase i) ⊆ good ∪ bad := by
      intro j hj
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      by_cases h : f (mv (pairVert i j hne)) = Q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, h⟩)
    have hgood_gt : r' < good.card := by
      have h1 : l - 1 ≤ good.card + bad.card := by
        calc l - 1 = (Finset.univ.erase i : Finset (Fin l)).card := by simp
          _ ≤ (good ∪ bad).card := Finset.card_le_card hcover
          _ ≤ good.card + bad.card := Finset.card_union_le _ _
      omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
    obtain ⟨hne₀, hQ₀⟩ := (Finset.mem_filter.mp hj₀).2
    have hadj₀ : T2.toSimpleGraph.Adj (iv i) (mv (pairVert i j₀ hne₀)) :=
      Or.inl ⟨0, rfl, rfl, (pairVert_mem_parents (l := l) 0 i j₀ hne₀).1⟩
    have hTadj : T.Adj Q (f (iv i)) := (hQ₀ ▸ hf_adj _ _ hadj₀).symm
    have hnot_child : ¬ T.dist Q root < T.dist (f (iv i)) root := by
      intro hlt
      rw [← Set.ncard_coe_finset] at hgood_gt
      have hle : (good : Set (Fin l)).ncard ≤
          { u : V | block u = Q ∧ ∃ v : V, block v = f (iv i) ∧ G.Adj u v }.ncard := by
        let g : Fin l → V := fun j =>
          if hne : i ≠ j then φ (mv (pairVert i j hne)) else φ (iv i)
        refine Set.ncard_le_ncard_of_injOn g ?_ ?_ (Set.toFinite _)
        · intro j hj
          obtain ⟨hne, hQj⟩ := (Finset.mem_filter.mp hj).2
          have hadjj : T2.toSimpleGraph.Adj (iv i) (mv (pairVert i j hne)) :=
            Or.inl ⟨0, rfl, rfl, (pairVert_mem_parents (l := l) 0 i j hne).1⟩
          have hgj : g j = φ (mv (pairVert i j hne)) := dite_of_pos hne
          rw [hgj]
          exact ⟨hQj, φ (iv i), rfl, (φ.toHom.map_rel' hadjj).symm⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          obtain ⟨h1, _⟩ := (Finset.mem_filter.mp hj₁).2
          obtain ⟨h2, _⟩ := (Finset.mem_filter.mp hj₂).2
          have hg1 : g j₁ = φ (mv (pairVert i j₁ h1)) := dite_of_pos h1
          have hg2 : g j₂ = φ (mv (pairVert i j₂ h2)) := dite_of_pos h2
          rw [hg1, hg2] at heq
          exact pairVert_inj_right h1 h2 (eq_of_heq (Sigma.mk.inj (φ.injective heq)).2)
      have := hle.trans (hcap (f (iv i)) Q hTadj.symm hlt)
      omega
    have hdist_lt : T.dist (f (iv i)) root < T.dist Q root := by
      rcases tree_adj_dist hT root hTadj with h | h <;> omega
    exact ⟨hTadj, hdist_lt, φ (mv (pairVert i j₀ hne₀)), hQ₀, φ.toHom.map_rel' hadj₀⟩
  let i₀ : Fin l := ⟨0, by omega⟩
  let P : ι := f (iv i₀)
  have hall_P : ∀ i : Fin l, f (iv i) = P := fun i =>
    tree_parent_unique hT root (hinit i).1 (hinit i).2.1 (hinit i₀).1 (hinit i₀).2.1
  have hl_le : l ≤ r' := by
    calc l = (Set.univ : Set (Fin l)).ncard := by simp
      _ ≤ { u : V | block u = P ∧ ∃ v : V, block v = Q ∧ G.Adj u v }.ncard :=
          Set.ncard_le_ncard_of_injOn (fun i => φ (iv i))
            (fun i _ => ⟨hall_P i, (hinit i).2.2⟩)
            (fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj (φ.injective h)).2)
            (Set.toFinite _)
      _ ≤ r' := hcap Q P (hinit i₀).1 (hinit i₀).2.1
  omega

/-! ### 5. Sharpness with anchors (Section 5) -/

/-- `H^+` contains `K_{r + 1, t}` for a three-layer graph `H ∈ C_{r, 2}`, and `K_{r + 2, t}`
    for a four-layer graph `H ∈ C_{r, 3}`. -/
theorem sharp_with_anchors_k_st (r t : ℕ) (_hr : 2 ≤ r) :
    (∃ H : LayeredGraph 2, H.InClass r ∧
      Nonempty ((completeBipartiteGraph (Fin (r + 1)) (Fin t)).Copy H.plusGraph)) ∧
    (∃ H : LayeredGraph 3, H.InClass r ∧
      Nonempty ((completeBipartiteGraph (Fin (r + 2)) (Fin t)).Copy H.plusGraph)) := by
  constructor
  · let H : LayeredGraph 2 :=
      { sz := fun
          | ⟨0, _⟩ => r
          | ⟨1, _⟩ => t
          | ⟨2, _⟩ => 0
        parents := fun
          | ⟨0, _⟩ => fun _ => Finset.univ
          | ⟨1, _⟩ => fun w => Fin.elim0 w }
    refine ⟨H, ?_, ⟨?_⟩⟩
    · rintro ⟨i, hi⟩ w
      match i with
      | 0 => simp [H]
      | 1 => exact Fin.elim0 w
    · let φ : Fin (r + 1) ⊕ Fin t → H.PlusVert
        | Sum.inl a => if ha : a.val < r then Sum.inr ⟨0, ⟨a.val, ha⟩⟩ else Sum.inl 1
        | Sum.inr b => Sum.inr ⟨1, b⟩
      exact ⟨⟨φ, @fun u v hadj => by
        rcases u with a | b <;> rcases v with a' | b'
        · exact absurd hadj (by simp [completeBipartiteGraph])
        · dsimp only [φ]
          split_ifs with ha
          · exact Or.inl ⟨0, rfl, rfl, Finset.mem_univ _⟩
          · simp [LayeredGraph.plusGraph, LayeredGraph.plusLayer]
        · dsimp only [φ]
          split_ifs with ha
          · exact Or.inr ⟨0, rfl, rfl, Finset.mem_univ _⟩
          · simp [LayeredGraph.plusGraph, LayeredGraph.plusLayer]
        · exact absurd hadj (by simp [completeBipartiteGraph])⟩, by
        rintro u v heq
        change φ u = φ v at heq
        rcases u with a | b <;> rcases v with a' | b' <;> dsimp only [φ] at heq
        · by_cases h1 : a.val < r <;> by_cases h2 : a'.val < r <;>
            simp only [h1, h2, ↓reduceDIte] at heq
          · exact congrArg Sum.inl (Fin.ext (by
              have hv : (⟨a.val, h1⟩ : Fin r) = ⟨a'.val, h2⟩ :=
                eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2
              exact congrArg (fun x : Fin r => x.val) hv))
          · cases heq
          · cases heq
          · exact congrArg Sum.inl (Fin.ext (by omega))
        · by_cases h1 : a.val < r <;> simp only [h1, ↓reduceDIte] at heq
          · exact absurd (congrArg (fun t => t.1.val) (Sum.inr.inj heq)) (by simp)
          · cases heq
        · by_cases h2 : a'.val < r <;> simp only [h2, ↓reduceDIte] at heq
          · exact absurd (congrArg (fun t => t.1.val) (Sum.inr.inj heq)) (by simp)
          · cases heq
        · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2)⟩
  · let H : LayeredGraph 3 :=
      { sz := fun
          | ⟨0, _⟩ => 0
          | ⟨1, _⟩ => r
          | ⟨2, _⟩ => t
          | ⟨3, _⟩ => 0
        parents := fun
          | ⟨0, _⟩ => fun _ => ∅
          | ⟨1, _⟩ => fun _ => Finset.univ
          | ⟨2, _⟩ => fun w => Fin.elim0 w }
    let φ : Fin (r + 2) ⊕ Fin t → H.PlusVert
      | Sum.inl a =>
          if ha : a.val < r then Sum.inr ⟨1, ⟨a.val, ha⟩⟩
          else if a.val = r then Sum.inl 0
          else Sum.inl 2
      | Sum.inr b => Sum.inr ⟨2, b⟩
    refine ⟨H, ?_, ⟨⟨⟨φ, ?_⟩, ?_⟩⟩⟩
    · rintro ⟨i, hi⟩ w
      match i with
      | 0 => simp [H]
      | 1 => simp [H]
      | 2 => exact Fin.elim0 w
    · rintro (a | b) (a' | b') hadj
      · exact absurd hadj (by simp [completeBipartiteGraph])
      · dsimp only [φ]
        split_ifs with h1 h2
        · exact Or.inl ⟨1, rfl, rfl, Finset.mem_univ _⟩
        · simp [LayeredGraph.plusGraph, LayeredGraph.plusLayer]
        · simp [LayeredGraph.plusGraph, LayeredGraph.plusLayer]
      · dsimp only [φ]
        split_ifs with h1 h2
        · exact Or.inr ⟨1, rfl, rfl, Finset.mem_univ _⟩
        · simp [LayeredGraph.plusGraph, LayeredGraph.plusLayer]
        · simp [LayeredGraph.plusGraph, LayeredGraph.plusLayer]
      · exact absurd hadj (by simp [completeBipartiteGraph])
    · rintro u v heq
      change φ u = φ v at heq
      rcases u with a | b <;> rcases v with a' | b' <;> dsimp only [φ] at heq
      · by_cases h1 : a.val < r <;> by_cases h2 : a'.val < r
        · simp only [h1, h2, ↓reduceDIte] at heq
          exact congrArg Sum.inl (Fin.ext (by
            have hv : (⟨a.val, h1⟩ : Fin r) = ⟨a'.val, h2⟩ :=
              eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2
            exact congrArg (fun x : Fin r => x.val) hv))
        · simp only [h1, h2, ↓reduceDIte] at heq
          by_cases h4 : a'.val = r <;> simp only [h4, ↓reduceIte] at heq <;> cases heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          by_cases h3 : a.val = r <;> simp only [h3, ↓reduceIte] at heq <;> cases heq
        · simp only [h1, h2, ↓reduceDIte] at heq
          by_cases h3 : a.val = r <;> by_cases h4 : a'.val = r <;>
            simp only [h3, h4, ↓reduceIte] at heq
          · exact congrArg Sum.inl (Fin.ext (by omega))
          · exact absurd (congrArg Fin.val (Sum.inl.inj heq)) (by simp)
          · exact absurd (congrArg Fin.val (Sum.inl.inj heq)) (by simp)
          · exact congrArg Sum.inl (Fin.ext (by omega))
      · by_cases h1 : a.val < r
        · simp only [h1, ↓reduceDIte] at heq
          exact absurd (congrArg (fun t => t.1.val) (Sum.inr.inj heq)) (by simp)
        · simp only [h1, ↓reduceDIte] at heq
          by_cases h3 : a.val = r <;> simp only [h3, ↓reduceIte] at heq <;> cases heq
      · by_cases h2 : a'.val < r
        · simp only [h2, ↓reduceDIte] at heq
          exact absurd (congrArg (fun t => t.1.val) (Sum.inr.inj heq)) (by simp)
        · simp only [h2, ↓reduceDIte] at heq
          by_cases h4 : a'.val = r <;> simp only [h4, ↓reduceIte] at heq <;> cases heq
      · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr.inj heq)).2)

/-- Conditional matching lower bounds for `H^+` given a `K_{s, (s - 1)! + 1}` extremal bound
    (Alon–Rónyai–Szabó). -/
theorem sharp_with_anchors_of_norm_graph
    (hARS : ∀ s : ℕ, 2 ≤ s → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c * (n : ℝ) ^ (2 - 1 / (s : ℝ)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin s) (Fin ((s - 1).factorial + 1))) : ℝ))
    (r : ℕ) (hr : 2 ≤ r) :
    (∃ H : LayeredGraph 2, H.InClass r ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 1)) ≤ (extremalNumber n H.plusGraph : ℝ)) ∧
    (∃ H : LayeredGraph 3, H.InClass r ∧
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        c * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 2)) ≤ (extremalNumber n H.plusGraph : ℝ)) := by
  constructor
  · obtain ⟨H, hH, hcopy⟩ := (sharp_with_anchors_k_st r (r.factorial + 1) hr).1
    obtain ⟨c, hc, N₀, hlow⟩ := hARS (r + 1) (by omega)
    refine ⟨H, hH, c, hc, N₀, fun n hn => ?_⟩
    have h1 := hlow n hn
    simp only [Nat.cast_add, Nat.cast_one] at h1
    exact h1.trans (by exact_mod_cast extremalNumber_mono_copy hcopy n)
  · obtain ⟨H, hH, hcopy⟩ := (sharp_with_anchors_k_st r ((r + 1).factorial + 1) hr).2
    obtain ⟨c, hc, N₀, hlow⟩ := hARS (r + 2) (by omega)
    refine ⟨H, hH, c, hc, N₀, fun n hn => ?_⟩
    have h1 := hlow n hn
    rw [show r + 2 - 1 = r + 1 by omega] at h1
    simp only [Nat.cast_add, Nat.cast_ofNat] at h1
    exact h1.trans (by exact_mod_cast extremalNumber_mono_copy hcopy n)

/-! ### 6. Connected bipartite 2-degenerate graphs outside all `C_{m, d}` (Section 5) -/

/-- Vertex type of the explicit bipartite 2-degenerate graph avoiding `C_{m, d}` for all `d`:
    on each side `b : Bool`, one universal vertex, `m + 1` centres, and `m + 1` private leaves
    per centre of the opposite side. -/
abbrev NonLayeredVert (m : ℕ) :=
  Bool × (Unit ⊕ Fin (m + 1) ⊕ (Fin (m + 1) × Fin (m + 1)))

private def nonLayeredRoleAdj {m : ℕ} :
    (Unit ⊕ Fin (m + 1) ⊕ (Fin (m + 1) × Fin (m + 1))) →
    (Unit ⊕ Fin (m + 1) ⊕ (Fin (m + 1) × Fin (m + 1))) → Prop
  | Sum.inl (), _ => True
  | _, Sum.inl () => True
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr (j', _)) => j = j'
  | Sum.inr (Sum.inr (j, _)), Sum.inr (Sum.inl j') => j = j'
  | _, _ => False

/-- Explicit bipartite 2-degenerate graph forbidding containment in any `H ∈ C_{m, d}`. -/
def nonLayeredGraph (m : ℕ) : SimpleGraph (NonLayeredVert m) where
  Adj p q := p.1 ≠ q.1 ∧ nonLayeredRoleAdj p.2 q.2
  symm := ⟨by
    rintro ⟨b₁, x₁⟩ ⟨b₂, x₂⟩ ⟨hb, hr⟩
    refine ⟨hb.symm, ?_⟩
    rcases x₁ with ⟨⟩ | j₁ | ⟨j₁, k₁⟩ <;> rcases x₂ with ⟨⟩ | j₂ | ⟨j₂, k₂⟩ <;>
      simp_all [nonLayeredRoleAdj]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma lower_layer_nbrs_le {m d : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : LayeredGraph d} (hH : H.InClass m) (φ : G.Copy H.toSimpleGraph) (v : V) :
    (Finset.univ.filter fun u : V => G.Adj u v ∧ (φ u).1.val + 1 = (φ v).1.val).card ≤ m := by
  rcases hφv : φ v with ⟨iv, xv⟩
  cases iv using Fin.cases with
  | zero => simp
  | succ k =>
    let f : Fin (H.sz k.castSucc) → H.Vert := fun x => ⟨k.castSucc, x⟩
    have hle : (Finset.univ.filter fun u : V =>
        G.Adj u v ∧ (φ u).1.val + 1 = ((⟨k.succ, xv⟩ : H.Vert)).1.val).card ≤
        ((H.parents k xv).image f).card := by
      refine Finset.card_le_card_of_injOn (fun u => φ u) ?_
        (fun _ _ _ _ h => φ.injective h)
      intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hadj : H.Adj (φ u) (φ v) := φ.toHom.map_rel' hu.1
      rw [hφv] at hadj
      rcases hφu : φ u with ⟨iu, xu⟩
      rw [hφu] at hadj hu
      have hval : iu.val = k.val := by
        have h2 := hu.2; simp at h2; exact h2
      have hiu : iu = k.castSucc := Fin.ext hval
      subst hiu
      dsimp only
      rw [hφu]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨xu, layered_adj_succ.mp hadj, rfl⟩)
    exact hle.trans (Finset.card_image_le.trans (hH k xv))

/-- For every `m ≥ 2`, `nonLayeredGraph m` is connected, bipartite, of minimum degree `2` and
    degeneracy `2`, and is not a subgraph of any layered graph in `C_{m, d}`. -/
theorem non_layered_two_degenerate (m : ℕ) (_hm : 2 ≤ m) :
    (nonLayeredGraph m).Connected ∧
      IsBipartite (nonLayeredGraph m) ∧
      MinDegEq (nonLayeredGraph m) 2 ∧
      DegeneracyEq (nonLayeredGraph m) 2 ∧
      ∀ (d : ℕ) (H : LayeredGraph d), H.InClass m →
        IsEmpty ((nonLayeredGraph m).Copy H.toSimpleGraph) := by
  let u0 : NonLayeredVert m := (false, Sum.inl ())
  let u1 : NonLayeredVert m := (true, Sum.inl ())
  let z0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  have hne_b : ∀ b : Bool, b ≠ !b := fun b => by cases b <;> simp
  have hConn : (nonLayeredGraph m).Connected := by
    have hreach : ∀ v : NonLayeredVert m, (nonLayeredGraph m).Reachable u0 v := by
      rintro ⟨b, x⟩
      cases b
      · have h1 : (nonLayeredGraph m).Adj u0 u1 := ⟨hne_b false, trivial⟩
        have h2 : (nonLayeredGraph m).Adj u1 (false, x) := ⟨(hne_b false).symm, trivial⟩
        exact h1.reachable.trans h2.reachable
      · have h1 : (nonLayeredGraph m).Adj u0 (true, x) := ⟨hne_b false, trivial⟩
        exact h1.reachable
    exact { preconnected := fun v w => (hreach v).symm.trans (hreach w), nonempty := ⟨u0⟩ }
  have hBip : IsBipartite (nonLayeredGraph m) := ⟨Prod.fst, fun _ _ h => h.1⟩
  have hleaf_nbrs : ∀ (b : Bool) (j k : Fin (m + 1)),
      (nonLayeredGraph m).neighborSet (b, Sum.inr (Sum.inr (j, k))) =
        {(!b, Sum.inl ()), (!b, Sum.inr (Sum.inl j))} := by
    intro b j k
    ext ⟨b', x⟩
    simp only [SimpleGraph.mem_neighborSet, nonLayeredGraph, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hb, hr⟩
      have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
      rcases x with ⟨⟩ | j' | ⟨j', k'⟩
      · exact Or.inl ⟨hb', rfl⟩
      · simp only [nonLayeredRoleAdj] at hr; exact Or.inr ⟨hb', by rw [hr]⟩
      · exact hr.elim
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨hne_b b, ?_⟩
      · trivial
      · rfl
  have hMinGe : MinDegGe (nonLayeredGraph m) 2 := by
    rintro ⟨b, x⟩
    have two_of : ∀ (a c : NonLayeredVert m), a ≠ c →
        (nonLayeredGraph m).Adj (b, x) a → (nonLayeredGraph m).Adj (b, x) c →
        2 ≤ ((nonLayeredGraph m).neighborSet (b, x)).ncard := by
      intro a c hac ha hc
      calc 2 = ({a, c} : Finset (NonLayeredVert m)).card := (Finset.card_pair hac).symm
        _ = (({a, c} : Finset (NonLayeredVert m)) : Set _).ncard := (Set.ncard_coe_finset _).symm
        _ ≤ _ := Set.ncard_le_ncard (fun w hw => by
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hw
          rcases hw with rfl | rfl <;> assumption) (Set.toFinite _)
    rcases x with ⟨⟩ | j | ⟨j, k⟩
    · exact two_of (!b, Sum.inl ()) (!b, Sum.inr (Sum.inl z0)) (by simp)
        ⟨hne_b b, trivial⟩ ⟨hne_b b, trivial⟩
    · exact two_of (!b, Sum.inl ()) (!b, Sum.inr (Sum.inr (j, z0))) (by simp)
        ⟨hne_b b, trivial⟩ ⟨hne_b b, rfl⟩
    · rw [hleaf_nbrs, Set.ncard_pair (by simp)]
  have hMinW : ∃ v : NonLayeredVert m, ((nonLayeredGraph m).neighborSet v).ncard = 2 :=
    ⟨(false, Sum.inr (Sum.inr (z0, z0))), by rw [hleaf_nbrs, Set.ncard_pair (by simp)]⟩
  have hDeg : IsDegenerate (nonLayeredGraph m) 2 := by
    let rk : NonLayeredVert m → ℕ
      | (_, Sum.inl ()) => 0
      | (_, Sum.inr (Sum.inl _)) => 1
      | (_, Sum.inr (Sum.inr _)) => 2
    intro S hS
    obtain ⟨v, hvS, hmax⟩ := Finset.exists_max_image S rk hS
    refine ⟨v, hvS, ?_⟩
    rcases v with ⟨b, x⟩
    rcases x with ⟨⟩ | j | ⟨j, k⟩
    · have hsub : (nonLayeredGraph m).neighborSet (b, Sum.inl ()) ∩ (S : Set _) ⊆
          {(!b, Sum.inl ())} := by
        rintro ⟨b', x'⟩ ⟨⟨hb, _⟩, hx'S⟩
        have hle := hmax (b', x') hx'S
        have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
        rcases x' with ⟨⟩ | _ | _
        · exact Set.mem_singleton_iff.mpr (Prod.ext hb' rfl)
        · simp [rk] at hle
        · simp [rk] at hle
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · have hsub : (nonLayeredGraph m).neighborSet (b, Sum.inr (Sum.inl j)) ∩ (S : Set _) ⊆
          {(!b, Sum.inl ())} := by
        rintro ⟨b', x'⟩ ⟨⟨hb, hr⟩, hx'S⟩
        have hle := hmax (b', x') hx'S
        have hb' : b' = !b := by cases b <;> cases b' <;> simp_all
        rcases x' with ⟨⟩ | _ | _
        · exact Set.mem_singleton_iff.mpr (Prod.ext hb' rfl)
        · exact hr.elim
        · simp [rk] at hle
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    · exact (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)).trans
        (by rw [hleaf_nbrs, Set.ncard_pair (by simp)])
  have hno : ∀ (d : ℕ) (H : LayeredGraph d), H.InClass m →
      IsEmpty ((nonLayeredGraph m).Copy H.toSimpleGraph) := by
    intro d H hH
    refine ⟨fun φ => ?_⟩
    have hadj01 := copy_adj_val φ (show (nonLayeredGraph m).Adj u0 u1 from ⟨hne_b false, trivial⟩)
    have hex_b : ∃ b : Bool,
        (φ (b, Sum.inl ())).1.val + 1 = (φ (!b, Sum.inl ())).1.val := by
      rcases hadj01 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨b, hb_step⟩ := hex_b
    let i : ℕ := (φ (b, Sum.inl ())).1.val
    have hcent_eq : ∀ j : Fin (m + 1), (φ (b, Sum.inr (Sum.inl j))).1.val = i := by
      intro j
      have hadj_u : (nonLayeredGraph m).Adj (b, Sum.inr (Sum.inl j)) (!b, Sum.inl ()) :=
        ⟨hne_b b, trivial⟩
      have hc_lv := copy_adj_val φ hadj_u
      by_contra hne
      have hc_hi : (φ (b, Sum.inr (Sum.inl j))).1.val = i + 2 := by omega
      have hbad : m + 1 ≤ (Finset.univ.filter fun u : NonLayeredVert m =>
          (nonLayeredGraph m).Adj u (b, Sum.inr (Sum.inl j)) ∧
            (φ u).1.val + 1 = (φ (b, Sum.inr (Sum.inl j))).1.val).card := by
        calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := (Finset.card_fin _).symm
          _ ≤ _ := Finset.card_le_card_of_injOn
              (fun k : Fin (m + 1) => (!b, Sum.inr (Sum.inr (j, k))))
              (fun k _ => by
                have ha1 : (nonLayeredGraph m).Adj (!b, Sum.inr (Sum.inr (j, k)))
                    (b, Sum.inr (Sum.inl j)) := ⟨(hne_b b).symm, rfl⟩
                have ha2 : (nonLayeredGraph m).Adj (!b, Sum.inr (Sum.inr (j, k)))
                    (b, Sum.inl ()) := ⟨(hne_b b).symm, trivial⟩
                have h1 := copy_adj_val φ ha1
                have h2 := copy_adj_val φ ha2
                exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, ha1, by dsimp only; omega⟩))
              (fun _ _ _ _ h => by simpa using h)
      exact absurd (hbad.trans (lower_layer_nbrs_le hH φ _)) (by omega)
    have hbad : m + 1 ≤ (Finset.univ.filter fun u : NonLayeredVert m =>
        (nonLayeredGraph m).Adj u (!b, Sum.inl ()) ∧
          (φ u).1.val + 1 = (φ (!b, Sum.inl ())).1.val).card := by
      calc m + 1 = (Finset.univ : Finset (Fin (m + 1))).card := (Finset.card_fin _).symm
        _ ≤ _ := Finset.card_le_card_of_injOn
            (fun j : Fin (m + 1) => (b, Sum.inr (Sum.inl j)))
            (fun j _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨hne_b b, trivial⟩, by rw [hcent_eq j]; exact hb_step⟩))
            (fun _ _ _ _ h => by simpa using h)
    exact absurd (hbad.trans (lower_layer_nbrs_le hH φ _)) (by omega)
  exact ⟨hConn, hBip, ⟨hMinGe, hMinW⟩, degeneracyEq_of_minDegGe hDeg hMinGe, hno⟩

end Layered
