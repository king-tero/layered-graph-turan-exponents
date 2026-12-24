import Layered.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary-alphabet lower-bound construction (Section 3)

Purely finite `Fintype`/`Finset` formalization of Sections 3.1–3.4:
1. `lemma_alphabet` (Section 3.1, Lemma 4): cost of the middle symbol under regular laws.
2. Finite Bernoulli weights, `lemma_regular` (Section 3.2, Lemma 5), and host-order / edge
   concentration.
3. `StructureL_r`, binary entropy, `lemma_criterion` (Section 3.3, Lemma 6), and
   `exists_clean_thinned_host`.
4. `azuma_perms`: Azuma–Hoeffding concentration for independent uniform permutations.
-/

namespace Layered

open scoped BigOperators
open scoped Classical

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (h1 a (Finset.mem_insert_self a s))
      (ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      ((h0 a (Finset.mem_insert_self a s)).trans (h1 a (Finset.mem_insert_self a s)))

private lemma prod_le_one_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  (prod_le_prod_nonneg s h0 h1).trans_eq Finset.prod_const_one

private lemma sum_biUnion_le_sum_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hu := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hint : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
    linarith

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : ∑ i ∈ s, ∑ j ∈ s, 2 * f i * f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
    have : ∀ i, ∑ j ∈ s, 2 * f i * f j = (2 * f i) * ∑ j ∈ s, f j := fun i => by
      rw [Finset.mul_sum]
    simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, h2, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith

/-! ### Part 1: Alphabet lemma (Section 3.1) -/

private def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

private lemma boolSign_boolDot {k : ℕ} (x y : Fin k → Bool) :
    boolSign (boolDot x y) = ∏ i : Fin k, if x i && y i then (-1 : ℝ) else 1 := by
  unfold boolDot boolSign
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hfilt : (Finset.univ.filter fun i : Fin k => (x i && y i) = true) =
      (Finset.univ.filter fun i : Fin k => x i = true ∧ y i = true) := by
    ext i
    simp [Bool.and_eq_true]
  rw [hfilt]
  set c := (Finset.univ.filter fun i : Fin k => x i = true ∧ y i = true).card
  by_cases hc : Odd c
  · simp [hc, hc.neg_one_pow]
  · have hev : Even c := Nat.not_odd_iff_even.mp hc
    simp [hc, hev.neg_one_pow]

private lemma boolDot_comm {k : ℕ} (x y : Fin k → Bool) : boolDot x y = boolDot y x := by
  unfold boolDot
  have hf : (Finset.univ.filter fun i : Fin k => x i = true ∧ y i = true) =
      (Finset.univ.filter fun i : Fin k => y i = true ∧ x i = true) := by
    ext i; simp [and_comm]
  rw [hf]

private lemma alphaAdj_symm {k : ℕ} {u v : Alpha k} (h : alphaAdj u v) : alphaAdj v u := by
  unfold alphaAdj at h ⊢
  rw [Bool.xor_comm, boolDot_comm]
  exact h

private lemma alphaAdj_no_common_pair {k : ℕ} (y : Fin k → Bool) (z : Alpha k) :
    ¬ (alphaAdj z (y, false) ∧ alphaAdj z (y, true)) := by
  rintro ⟨h0, h1⟩
  rcases z with ⟨x, b⟩
  unfold alphaAdj at h0 h1
  dsimp at h0 h1
  cases b <;> simp_all

private lemma alphaAdj_indicator {k : ℕ} (u : Alpha k) (y : Fin k → Bool) (b : Bool) :
    (if alphaAdj u (y, b) then (1 : ℝ) else 0) =
      (1 + boolSign b * (boolSign u.2 * boolSign (boolDot u.1 y))) / 2 := by
  rcases u with ⟨x, a⟩
  unfold alphaAdj boolSign
  dsimp only
  have h : ∀ d : Bool, (if (a ^^ b) = d then (1 : ℝ) else 0) =
      (1 + (if b = true then -1 else 1) * ((if a = true then -1 else 1) * if d = true then -1 else 1)) / 2 := by
    intro d; cases d <;> cases a <;> cases b <;> norm_num
  exact h (boolDot x y)

private lemma boolDot_orthogonality {k : ℕ} (x x' : Fin k → Bool) :
    ∑ y : Fin k → Bool, boolSign (boolDot x y) * boolSign (boolDot x' y) =
      if x = x' then (2 : ℝ) ^ k else 0 := by
  have hterm : ∀ y : Fin k → Bool,
      boolSign (boolDot x y) * boolSign (boolDot x' y) =
        ∏ i : Fin k, if xor (x i) (x' i) && y i then (-1 : ℝ) else 1 := by
    intro y
    rw [boolSign_boolDot, boolSign_boolDot, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i <;> cases x' i <;> cases y i <;> norm_num
  simp_rw [hterm]
  rw [show (∑ y : Fin k → Bool, ∏ i : Fin k, if (x i ^^ x' i) && y i then (-1 : ℝ) else 1) =
      ∏ i : Fin k, ∑ b : Bool, (if (x i ^^ x' i) && b then (-1 : ℝ) else 1) from
    (Fintype.prod_sum fun i (b : Bool) => if (x i ^^ x' i) && b then (-1 : ℝ) else 1).symm]
  split_ifs with hxx'
  · subst hxx'; simp
  · have ⟨i, hi⟩ : ∃ i, x i ≠ x' i := Function.ne_iff.mp hxx'
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hx : x i <;> cases hx' : x' i <;> simp_all

private lemma card_alphaAdj_right {k : ℕ} (u : Alpha k) :
    (Finset.univ.filter fun v : Alpha k => alphaAdj u v).card = 2 ^ k := by
  rcases u with ⟨x, a⟩
  have hcard : (Finset.univ.filter fun v : Alpha k => alphaAdj (x, a) v) =
      Finset.univ.image (fun y : Fin k → Bool => (y, xor a (boolDot x y))) := by
    ext ⟨y, b⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro h
      have h' : xor a b = boolDot x y := (Finset.mem_filter.mp h).2
      refine ⟨y, rfl, ?_⟩
      cases hc : boolDot x y <;> cases a <;> cases b <;> simp_all
    · rintro ⟨y', rfl, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold alphaAdj; dsimp only
      cases boolDot x y' <;> cases a <;> simp
  rw [hcard, Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).1)]
  simp

private lemma card_alpha {k : ℕ} : Fintype.card (Alpha k) = 2 ^ (k + 1) := by
  simp [Alpha, pow_succ]

private lemma selectorPhi_nonneg {k r : ℕ} (f : Selector k) (T : Fin r → Alpha k) :
    0 ≤ selectorPhi f T := by
  unfold selectorPhi
  exact Real.logb_nonneg (by norm_num) (le_max_left _ _)

private lemma selectorPhi_le_k {k r : ℕ} (f : Selector k) (T : Fin r → Alpha k) :
    selectorPhi f T ≤ (k : ℝ) := by
  unfold selectorPhi
  have h1 : ((Finset.univ.filter fun y : Fin k → Bool =>
      ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ) ≤ (2 : ℝ) ^ k := by
    have hc := Finset.card_filter_le (Finset.univ : Finset (Fin k → Bool))
      (fun y => ∀ j : Fin r, alphaAdj (T j) (y, f y))
    have hc' : (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by simp
    exact_mod_cast hc.trans_eq hc'
  have hmax : max (1 : ℝ) ((Finset.univ.filter fun y : Fin k → Bool =>
      ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ) ≤ (2 : ℝ) ^ k :=
    max_le (one_le_pow₀ (by norm_num)) h1
  calc Real.logb 2 (max 1 _) ≤ Real.logb 2 ((2 : ℝ) ^ k) :=
        Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax
    _ = (k : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma abs_prod_sub_pow_le {n : ℕ} (a : Fin n → ℝ) (b : ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    |∏ j : Fin n, a j - b ^ n| ≤ ∑ j : Fin n, |a j - b| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, pow_succ']
    have hsplit : a 0 * ∏ j : Fin m, a j.succ - b * b ^ m =
        (a 0 - b) * ∏ j : Fin m, a j.succ + b * (∏ j : Fin m, a j.succ - b ^ m) := by ring
    rw [hsplit]
    have hprod0 : 0 ≤ ∏ j : Fin m, a j.succ := Finset.prod_nonneg fun j _ => (ha j.succ).1
    have hprod1 : ∏ j : Fin m, a j.succ ≤ 1 := prod_le_one_nonneg Finset.univ _
      (fun j _ => (ha j.succ).1) (fun j _ => (ha j.succ).2)
    calc |(a 0 - b) * ∏ j : Fin m, a j.succ + b * (∏ j : Fin m, a j.succ - b ^ m)|
        ≤ |(a 0 - b) * ∏ j : Fin m, a j.succ| + |b * (∏ j : Fin m, a j.succ - b ^ m)| :=
          abs_add_le _ _
      _ = |a 0 - b| * (∏ j : Fin m, a j.succ) + b * |∏ j : Fin m, a j.succ - b ^ m| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hprod0, abs_of_nonneg hb0]
      _ ≤ |a 0 - b| * 1 + 1 * ∑ j : Fin m, |a j.succ - b| := by
          gcongr
          exact ih (fun j => a j.succ) (fun j => ha j.succ)
      _ = |a 0 - b| + ∑ j : Fin m, |a j.succ - b| := by ring

private lemma alphabet_light_bound {k r : ℕ} (ν : Fin r → Alpha k → ℝ)
    (hprob : ∀ j, IsProbDist (ν j))
    (hlight : ∀ j (x : Fin k → Bool), ν j (x, false) + ν j (x, true) ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2))
    (f : Selector k) :
    ∑ T : Fin r → Alpha k, (∏ j : Fin r, ν j (T j)) *
        max (1 : ℝ) ((Finset.univ.filter fun y : Fin k → Bool =>
          ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ) ≤
      1 + (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ r + (r : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
  let F : Fin r → (Fin k → Bool) → ℝ := fun j y =>
    ∑ u : Alpha k, ν j u * (boolSign u.2 * boolSign (boolDot u.1 y))
  have hF_single : ∀ j y,
      ∑ u : Alpha k, ν j u * (if alphaAdj u (y, f y) then (1 : ℝ) else 0) =
        (1 + boolSign (f y) * F j y) / 2 := by
    intro j y
    simp_rw [alphaAdj_indicator, F, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    congr 1
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, (hprob j).2]
    congr 1
    refine Finset.sum_congr rfl fun u _ => by ring
  have hF_bounds : ∀ j y, 0 ≤ (1 + boolSign (f y) * F j y) / 2 ∧
      (1 + boolSign (f y) * F j y) / 2 ≤ 1 := by
    intro j y
    rw [← hF_single j y]
    constructor
    · refine Finset.sum_nonneg fun u _ => mul_nonneg ((hprob j).1 u) (by split_ifs <;> norm_num)
    · calc ∑ u : Alpha k, ν j u * (if alphaAdj u (y, f y) then (1 : ℝ) else 0)
          ≤ ∑ u : Alpha k, ν j u * 1 := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ((hprob j).1 u)
            split_ifs <;> norm_num
        _ = 1 := by simp [(hprob j).2]
  have hF_l2 : ∀ j, ∑ y : Fin k → Bool, (F j y) ^ 2 ≤ (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ (-(k : ℝ) / 2)) := by
    intro j
    let d : (Fin k → Bool) → ℝ := fun x => ν j (x, false) - ν j (x, true)
    have hF_eq : ∀ y, F j y = ∑ x : Fin k → Bool, d x * boolSign (boolDot x y) := by
      intro y
      simp only [F, d, Fintype.sum_prod_type, Fintype.sum_bool]
      refine Finset.sum_congr rfl fun x _ => by
        simp only [boolSign]; cases boolDot x y <;> simp <;> ring
    have hparseval : ∑ y : Fin k → Bool, (F j y) ^ 2 = (2 : ℝ) ^ k * ∑ x : Fin k → Bool, (d x) ^ 2 := by
      calc ∑ y : Fin k → Bool, (F j y) ^ 2
          = ∑ y, ∑ x, ∑ x', d x * d x' * (boolSign (boolDot x y) * boolSign (boolDot x' y)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [hF_eq y, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x' _ => by ring
        _ = ∑ x, ∑ x', d x * d x' * ∑ y, boolSign (boolDot x y) * boolSign (boolDot x' y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x' _ => by rw [← Finset.mul_sum]
        _ = (2 : ℝ) ^ k * ∑ x : Fin k → Bool, (d x) ^ 2 := by
            simp_rw [boolDot_orthogonality]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by simp [sq]; ring
    rw [hparseval]
    gcongr
    calc ∑ x : Fin k → Bool, (d x) ^ 2
        ≤ ∑ x : Fin k → Bool, (2 * (2 : ℝ) ^ (-(k : ℝ) / 2)) * (ν j (x, false) + ν j (x, true)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have h0 := (hprob j).1 (x, false)
          have h1 := (hprob j).1 (x, true)
          have hle := hlight j x
          have hsq : (ν j (x, false) - ν j (x, true)) ^ 2 ≤ (ν j (x, false) + ν j (x, true)) ^ 2 := by
            nlinarith
          nlinarith
      _ = 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) * ∑ x : Fin k → Bool, (ν j (x, false) + ν j (x, true)) := by
          rw [← Finset.mul_sum]
      _ = 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          have hsum : ∑ x : Fin k → Bool, (ν j (x, false) + ν j (x, true)) = 1 := by
            have := (hprob j).2
            rw [Fintype.sum_prod_type] at this
            simpa [Fintype.sum_bool, add_comm] using this
          rw [hsum, mul_one]
  have hF_l1 : ∀ j, ∑ y : Fin k → Bool, |F j y| / 2 ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) / 4) := by
    intro j
    have hcs := sq_sum_le_card_mul_sum_sq' (s := (Finset.univ : Finset (Fin k → Bool)))
      (f := fun y => |F j y|)
    simp_rw [sq_abs] at hcs
    have hcard : ((Finset.univ : Finset (Fin k → Bool)).card : ℝ) = (2 : ℝ) ^ k := by simp
    rw [hcard] at hcs
    have hlhs : 0 ≤ ∑ y : Fin k → Bool, |F j y| / 2 := Finset.sum_nonneg fun _ _ => by positivity
    have hrhs : 0 ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) / 4) := by positivity
    have hsq_half : ((2 : ℝ) ^ (-(k : ℝ) / 4)) ^ 2 = (2 : ℝ) ^ (-(k : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    have hmul := mul_le_mul_of_nonneg_left (hF_l2 j) (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)
    have hdiv : ∑ y : Fin k → Bool, |F j y| / 2 = (∑ y : Fin k → Bool, |F j y|) / 2 :=
      (Finset.sum_div _ _ _).symm
    have h2k_sq_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by positivity
    have hsq_le : (∑ y : Fin k → Bool, |F j y| / 2) ^ 2 ≤
        ((2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) / 4)) ^ 2 := by
      rw [hdiv, div_pow, mul_pow, hsq_half]
      nlinarith
    exact (sq_le_sq₀ hlhs hrhs).mp hsq_le
  have hmax_le : ∀ T : Fin r → Alpha k,
      max (1 : ℝ) ((Finset.univ.filter fun y : Fin k → Bool =>
        ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ) ≤
      1 + ((Finset.univ.filter fun y : Fin k → Bool =>
        ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ) := fun T =>
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) (Finset.univ.filter fun y : Fin k → Bool =>
      ∀ j : Fin r, alphaAdj (T j) (y, f y)).card]) (by linarith)
  have hprod_sum : ∑ T : Fin r → Alpha k, ∏ j : Fin r, ν j (T j) = 1 := by
    rw [← Fintype.prod_sum]
    simp [(hprob _).2]
  have hexp_card :
      ∑ T : Fin r → Alpha k, (∏ j : Fin r, ν j (T j)) *
        ((Finset.univ.filter fun y : Fin k → Bool =>
          ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ) ≤
      (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ r + (r : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
    have hrw : ∀ T : Fin r → Alpha k,
        ((Finset.univ.filter fun y : Fin k → Bool =>
          ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ) =
        ∑ y : Fin k → Bool, ∏ j : Fin r, (if alphaAdj (T j) (y, f y) then (1 : ℝ) else 0) := by
      intro T
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases h : ∀ j : Fin r, alphaAdj (T j) (y, f y)
      · simp [h]
      · push Not at h
        rcases h with ⟨j₀, hj₀⟩
        simp only [show ¬ ∀ j, alphaAdj (T j) (y, f y) from fun h' => hj₀ (h' j₀), ↓reduceIte,
          Nat.cast_zero]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    calc ∑ T : Fin r → Alpha k, (∏ j : Fin r, ν j (T j)) *
            ((Finset.univ.filter fun y : Fin k → Bool =>
              ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ)
        = ∑ y : Fin k → Bool, ∑ T : Fin r → Alpha k,
            ∏ j : Fin r, (ν j (T j) * (if alphaAdj (T j) (y, f y) then (1 : ℝ) else 0)) := by
          simp_rw [hrw, Finset.mul_sum, ← Finset.prod_mul_distrib]
          rw [Finset.sum_comm]
      _ = ∑ y : Fin k → Bool, ∏ j : Fin r, (1 + boolSign (f y) * F j y) / 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [show (∑ T : Fin r → Alpha k, ∏ j : Fin r,
                ν j (T j) * (if alphaAdj (T j) (y, f y) then (1 : ℝ) else 0)) =
              ∏ j : Fin r, ∑ u : Alpha k,
                ν j u * (if alphaAdj u (y, f y) then (1 : ℝ) else 0) from
            (Fintype.prod_sum fun j u =>
              ν j u * (if alphaAdj u (y, f y) then (1 : ℝ) else 0)).symm]
          exact Finset.prod_congr rfl fun j _ => hF_single j y
      _ ≤ ∑ y : Fin k → Bool, ((1 / 2 : ℝ) ^ r + ∑ j : Fin r, |F j y| / 2) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have htel := abs_prod_sub_pow_le (fun j => (1 + boolSign (f y) * F j y) / 2) (1 / 2)
            (fun j => hF_bounds j y) (by norm_num) (by norm_num)
          have hdiff : ∀ j, |(1 + boolSign (f y) * F j y) / 2 - 1 / 2| = |F j y| / 2 := by
            intro j
            rw [show (1 + boolSign (f y) * F j y) / 2 - 1 / 2 = boolSign (f y) * F j y / 2 by ring,
              abs_div, abs_mul, show |boolSign (f y)| = 1 by cases f y <;> simp [boolSign],
              one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          simp_rw [hdiff] at htel
          linarith [(abs_le.mp htel).2]
      _ = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ r + ∑ j : Fin r, ∑ y : Fin k → Bool, |F j y| / 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
            Finset.sum_comm]
      _ ≤ (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ r + ∑ _j : Fin r, (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) / 4) := by
          gcongr with j
          exact hF_l1 j
      _ = (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ r + (r : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
          simp; ring
  calc ∑ T : Fin r → Alpha k, (∏ j : Fin r, ν j (T j)) *
          max (1 : ℝ) ((Finset.univ.filter fun y : Fin k → Bool =>
            ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ)
      ≤ ∑ T : Fin r → Alpha k, (∏ j : Fin r, ν j (T j)) *
          (1 + ((Finset.univ.filter fun y : Fin k → Bool =>
            ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ)) :=
        Finset.sum_le_sum fun T _ =>
          mul_le_mul_of_nonneg_left (hmax_le T) (Finset.prod_nonneg fun j _ => (hprob j).1 _)
    _ = (∑ T : Fin r → Alpha k, ∏ j : Fin r, ν j (T j)) +
          ∑ T : Fin r → Alpha k, (∏ j : Fin r, ν j (T j)) *
            ((Finset.univ.filter fun y : Fin k → Bool =>
              ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ) := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
    _ ≤ 1 + (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ r + (r : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
        linarith [hprod_sum, hexp_card]

private lemma logb_jensen {α : Type*} [Fintype α] (w g : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) (hg : ∀ a, 0 < g a) :
    ∑ a, w a * Real.logb 2 (g a) ≤ Real.logb 2 (∑ a, w a * g a) := by
  set M := ∑ a, w a * g a
  have hne : Nonempty α := by
    by_contra h
    have he := not_nonempty_iff.mp h
    simp at hw1
  have hM : 0 < M := by
    have ⟨a₀, ha₀⟩ : ∃ a₀, 0 < w a₀ := by
      by_contra h
      push Not at h
      have h0 : ∑ a, w a ≤ 0 := Finset.sum_nonpos fun a _ => h a
      linarith
    calc 0 < w a₀ * g a₀ := mul_pos ha₀ (hg a₀)
      _ ≤ M := Finset.single_le_sum (fun a _ => mul_nonneg (hw0 a) (hg a).le) (Finset.mem_univ a₀)
  have hlog : ∑ a, w a * Real.log (g a) ≤ Real.log M := by
    have hle : ∑ a, w a * Real.log (g a / M) ≤ ∑ a, w a * (g a / M - 1) :=
      Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hg a) hM)) (hw0 a)
    have hlhs : ∑ a, w a * Real.log (g a / M) = (∑ a, w a * Real.log (g a)) - Real.log M := by
      simp_rw [Real.log_div (hg _).ne' hM.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hw1, one_mul]
    have hrhs : ∑ a, w a * (g a / M - 1) = 0 := by
      simp_rw [mul_sub, mul_one, mul_div_assoc', Finset.sum_sub_distrib, ← Finset.sum_div, hw1]
      exact sub_eq_zero.mpr (div_self hM.ne')
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hlog hlog2.le

/-- Lemma 4 (Section 3.1, `(L5)`): expected selector cost under independent regular laws. -/
theorem lemma_alphabet (r : ℕ) (hr : 1 ≤ r) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∀ (μ : Fin r → Alpha k → ℝ),
        (∀ j : Fin r, IsRegularDist (δ / (32 * ((r : ℝ) + 1) ^ 2)) (μ j)) →
        ∀ f : Selector k,
          ∑ T : Fin r → Alpha k, (∏ j : Fin r, μ j (T j)) * selectorPhi f T ≤
            (k + 1 : ℝ) - ((r : ℝ) + 1) + δ / 16 +
              (r : ℝ) * ((r : ℝ) + 1) * (δ / (32 * ((r : ℝ) + 1) ^ 2)) := by
  have hc_pos : 0 < (2 : ℝ) ^ (δ / 16) - 1 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (δ / 16) := Real.one_lt_rpow (by norm_num) (by positivity)
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (((r : ℝ) + 1) * (2 : ℝ) ^ r / ((2 : ℝ) ^ (δ / 16) - 1))
  refine ⟨4 * m, fun k hk μ hμ f => ?_⟩
  set s : ℝ := (r : ℝ) + 1
  set η : ℝ := δ / (32 * s ^ 2)
  have hs2 : 2 ≤ s := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hη_lt_half : η < 1 / 2 := by
    have hs4 : (4 : ℝ) ≤ s ^ 2 := by nlinarith
    rw [show η = δ / (32 * s ^ 2) from rfl, div_lt_iff₀ (by positivity)]
    linarith
  let isLight : Fin r → (Fin k → Bool) → Prop :=
    fun j x => μ j (x, false) + μ j (x, true) ≤ (2 : ℝ) ^ (-(k : ℝ) / 2)
  let Z : Fin r → ℝ := fun j => ∑ u : Alpha k, if isLight j u.1 then μ j u else 0
  have hZ_sum : ∀ j, Z j + ∑ x ∈ Finset.univ.filter (fun x : Fin k → Bool => ¬ isLight j x),
      (μ j (x, false) + μ j (x, true)) = 1 := by
    intro j
    have hZj : Z j = ∑ x ∈ Finset.univ.filter (fun x : Fin k → Bool => isLight j x),
        (μ j (x, false) + μ j (x, true)) := by
      simp only [Z, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
    rw [hZj, Finset.sum_filter_add_sum_filter_not]
    have h1 := (hμ j).1.2
    rw [Fintype.sum_prod_type] at h1
    simpa [Fintype.sum_bool, add_comm] using h1
  have hZ_ge : ∀ j, 1 - η ≤ Z j := by
    intro j
    have hreg := (hμ j).2
    have hfilt : (Finset.univ.filter fun x : Fin k → Bool => ¬ isLight j x) =
        Finset.univ.filter fun x : Fin k → Bool =>
          (2 : ℝ) ^ (-(k : ℝ) / 2) < μ j (x, false) + μ j (x, true) := by
      ext x; simp [isLight]
    rw [← hfilt] at hreg
    linarith [hZ_sum j]
  have hZ_gt_half : ∀ j, 1 / 2 < Z j := fun j => by linarith [hZ_ge j]
  have hZ_pos : ∀ j, 0 < Z j := fun j => by linarith [hZ_gt_half j]
  have hZ_le_one : ∀ j, Z j ≤ 1 := by
    intro j
    have hnn : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin k → Bool => ¬ isLight j x),
        (μ j (x, false) + μ j (x, true)) :=
      Finset.sum_nonneg fun x _ => add_nonneg ((hμ j).1.1 _) ((hμ j).1.1 _)
    linarith [hZ_sum j]
  let ν : Fin r → Alpha k → ℝ := fun j u => if isLight j u.1 then μ j u / Z j else 0
  have hν_prob : ∀ j, IsProbDist (ν j) := by
    intro j
    refine ⟨fun u => ?_, ?_⟩
    · simp only [ν]; split_ifs
      · exact div_nonneg ((hμ j).1.1 u) (hZ_pos j).le
      · exact le_rfl
    · have : ∑ u : Alpha k, ν j u = Z j / Z j := by
        simp only [ν, Z, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
      rw [this, div_self (hZ_pos j).ne']
  have hν_light : ∀ j x, ν j (x, false) + ν j (x, true) ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
    intro j x
    simp only [ν]
    split_ifs with hx
    · rw [← add_div]
      calc (μ j (x, false) + μ j (x, true)) / Z j
          ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) / Z j := div_le_div_of_nonneg_right hx (hZ_pos j).le
        _ ≤ (2 : ℝ) ^ (-(k : ℝ) / 2) / (1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (hZ_gt_half j).le
        _ = 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) := by ring
    · linarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(k : ℝ) / 2) by positivity]
  have hsmall : 1 + (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ r + (r : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 4)) ≤
      (2 : ℝ) ^ ((k : ℝ) - (r : ℝ) + δ / 16) := by
    have hpow_k : (2 : ℝ) ^ (m : ℕ) ≤ (2 : ℝ) ^ ((k : ℝ) / 4) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (4 * m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hm_le : (m : ℝ) < (2 : ℝ) ^ (m : ℕ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    have hbig : s * (2 : ℝ) ^ r / ((2 : ℝ) ^ (δ / 16) - 1) ≤ (2 : ℝ) ^ ((k : ℝ) / 4) := by
      linarith
    have hneg4 : s * (2 : ℝ) ^ (-(k : ℝ) / 4) ≤ (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ (δ / 16) - 1) := by
      rw [show -(k : ℝ) / 4 = -((k : ℝ) / 4) by ring, Real.rpow_neg (by norm_num),
        one_div, inv_pow, ← div_eq_mul_inv, ← div_eq_inv_mul]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ hc_pos] at hbig
      linarith
    have hnegk : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ) / 4) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hmul := mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ (-(k : ℝ)) + (r : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 4) ≤
        (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ (δ / 16) - 1) by linarith) (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)
    have hk_cancel : (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hrhs_eq : (2 : ℝ) ^ ((k : ℝ) - (r : ℝ) + δ / 16) =
        (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ r * (2 : ℝ) ^ (δ / 16) := by
      rw [show (k : ℝ) - (r : ℝ) + δ / 16 = (k : ℝ) + (-(r : ℝ)) + δ / 16 by ring,
        Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
        Real.rpow_natCast, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    linarith
  have hν_exp : ∑ T : Fin r → Alpha k, (∏ j : Fin r, ν j (T j)) * selectorPhi f T ≤
      (k : ℝ) - (r : ℝ) + δ / 16 := by
    let wν : (Fin r → Alpha k) → ℝ := fun T => ∏ j : Fin r, ν j (T j)
    let gν : (Fin r → Alpha k) → ℝ := fun T =>
      max (1 : ℝ) ((Finset.univ.filter fun y : Fin k → Bool =>
        ∀ j : Fin r, alphaAdj (T j) (y, f y)).card : ℝ)
    have hw1 : ∑ T : Fin r → Alpha k, wν T = 1 := by
      change ∑ T : Fin r → Alpha k, ∏ j : Fin r, ν j (T j) = 1
      rw [← Fintype.prod_sum]; simp [(hν_prob _).2]
    have hjensen := logb_jensen wν gν
      (fun T => Finset.prod_nonneg fun j _ => (hν_prob j).1 _) hw1
      (fun T => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have hsum_pos : 0 < ∑ T : Fin r → Alpha k, wν T * gν T := by
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = ∑ T, wν T * 1 := by simp [hw1]
        _ ≤ _ := Finset.sum_le_sum fun T _ =>
            mul_le_mul_of_nonneg_left (le_max_left _ _)
              (Finset.prod_nonneg fun j _ => (hν_prob j).1 _)
    have hlhs_eq : ∑ T : Fin r → Alpha k, (∏ j : Fin r, ν j (T j)) * selectorPhi f T =
        ∑ T : Fin r → Alpha k, wν T * Real.logb 2 (gν T) := by
      refine Finset.sum_congr rfl fun T _ => by
        simp only [wν, gν, selectorPhi]
    have hbound_g : ∑ T : Fin r → Alpha k, wν T * gν T ≤
        1 + (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ r + (r : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 4)) := by
      refine (le_of_eq ?_).trans (alphabet_light_bound ν hν_prob hν_light f)
      refine Finset.sum_congr rfl fun T _ => by
        simp only [wν, gν]
    calc ∑ T, (∏ j, ν j (T j)) * selectorPhi f T
        = ∑ T, wν T * Real.logb 2 (gν T) := hlhs_eq
      _ ≤ Real.logb 2 (∑ T, wν T * gν T) := hjensen
      _ ≤ Real.logb 2 ((2 : ℝ) ^ ((k : ℝ) - (r : ℝ) + δ / 16)) :=
          Real.logb_le_logb_of_le (by norm_num) hsum_pos (hbound_g.trans hsmall)
      _ = (k : ℝ) - (r : ℝ) + δ / 16 := by
          rw [Real.logb_rpow (by norm_num) (by norm_num)]
  set Zprod : ℝ := ∏ j : Fin r, Z j
  have hZp0 : 0 ≤ Zprod := Finset.prod_nonneg fun j _ => (hZ_pos j).le
  have hZp1 : Zprod ≤ 1 := prod_le_one_nonneg Finset.univ Z
    (fun j _ => (hZ_pos j).le) (fun j _ => hZ_le_one j)
  have hμ_all_sum : ∑ T : Fin r → Alpha k, ∏ j : Fin r, μ j (T j) = 1 := by
    rw [← Fintype.prod_sum]; simp [(hμ _).1.2]
  have hμ_eq_ν : ∀ T : Fin r → Alpha k,
      (if ∀ j, isLight j (T j).1 then ∏ j, μ j (T j) else 0) = Zprod * ∏ j, ν j (T j) := by
    intro T
    split_ifs with hT
    · simp only [Zprod, ν, hT, ↓reduceIte, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by field_simp [(hZ_pos j).ne']
    · push Not at hT
      rcases hT with ⟨j₀, hj₀⟩
      symm
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [ν, hj₀]))
  have hbad_mass : ∑ T ∈ Finset.univ.filter (fun T : Fin r → Alpha k => ¬ ∀ j, isLight j (T j).1),
      ∏ j : Fin r, μ j (T j) = 1 - Zprod := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r → Alpha k)))
      (p := fun T => ∀ j, isLight j (T j).1) (f := fun T => ∏ j, μ j (T j))
    have hgood : ∑ T ∈ Finset.univ.filter (fun T : Fin r → Alpha k => ∀ j, isLight j (T j).1),
        ∏ j : Fin r, μ j (T j) = Zprod := by
      rw [Finset.sum_filter]
      simp_rw [hμ_eq_ν, ← Finset.mul_sum, ← Fintype.prod_sum]
      simp [(hν_prob _).2]
    linarith
  have h1mZp : 1 - Zprod ≤ (r : ℝ) * η := by
    have htel := abs_prod_sub_pow_le Z 1 (fun j => ⟨(hZ_pos j).le, hZ_le_one j⟩)
      zero_le_one le_rfl
    rw [one_pow] at htel
    calc 1 - Zprod ≤ ∑ j : Fin r, |Z j - 1| := by linarith [(abs_le.mp htel).1]
      _ = ∑ j : Fin r, (1 - Z j) := Finset.sum_congr rfl fun j _ => by
          rw [abs_of_nonpos (by linarith [hZ_le_one j])]; ring
      _ ≤ ∑ _j : Fin r, η := Finset.sum_le_sum fun j _ => by linarith [hZ_ge j]
      _ = (r : ℝ) * η := by simp
  have hsplit_phi := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin r → Alpha k)))
    (p := fun T => ∀ j, isLight j (T j).1)
    (f := fun T => (∏ j, μ j (T j)) * selectorPhi f T)
  have hgood_phi :
      ∑ T ∈ Finset.univ.filter (fun T : Fin r → Alpha k => ∀ j, isLight j (T j).1),
        (∏ j, μ j (T j)) * selectorPhi f T ≤ Zprod * ((k : ℝ) - (r : ℝ) + δ / 16) := by
    rw [Finset.sum_filter]
    have hrw : ∀ T : Fin r → Alpha k,
        (if ∀ j, isLight j (T j).1 then (∏ j, μ j (T j)) * selectorPhi f T else 0) =
          Zprod * ((∏ j, ν j (T j)) * selectorPhi f T) := by
      intro T
      rw [← mul_assoc, ← hμ_eq_ν T]; split_ifs <;> ring
    simp_rw [hrw, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hν_exp hZp0
  have hbad_phi :
      ∑ T ∈ Finset.univ.filter (fun T : Fin r → Alpha k => ¬ ∀ j, isLight j (T j).1),
        (∏ j, μ j (T j)) * selectorPhi f T ≤ (1 - Zprod) * (k : ℝ) := by
    calc _ ≤ ∑ T ∈ Finset.univ.filter (fun T : Fin r → Alpha k => ¬ ∀ j, isLight j (T j).1),
            (∏ j, μ j (T j)) * (k : ℝ) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (selectorPhi_le_k f T)
            (Finset.prod_nonneg fun j _ => (hμ j).1.1 _)
      _ = (1 - Zprod) * (k : ℝ) := by rw [← Finset.sum_mul, hbad_mass]
  have hstep : (1 - Zprod) * ((r : ℝ) - δ / 16) ≤ (r : ℝ) * η * s := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  linarith

/-! ### Part 2: Finite Bernoulli sums, regularity lemma (Section 3.2), and host moments -/

lemma bernoulliWeight_nonneg {α : Type*} [Fintype α] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : α → Bool) : 0 ≤ bernoulliWeight p S :=
  Finset.prod_nonneg fun a _ => by cases S a <;> simp <;> linarith

lemma bernoulli_sum_eq_one {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S : α → Bool, bernoulliWeight p S = 1 := by
  unfold bernoulliWeight
  rw [show (∑ S : α → Bool, ∏ a : α, if S a = true then p else 1 - p) =
      ∏ a : α, ∑ b : Bool, (if b = true then p else 1 - p) from
    (Fintype.prod_sum fun _ (b : Bool) => if b = true then p else 1 - p).symm]
  simp

lemma bernoulli_sum_filter_all_true {α : Type*} [Fintype α] [DecidableEq α]
    (S₀ : Finset α) (p : ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : α → Bool => ∀ a ∈ S₀, S a = true),
      bernoulliWeight p S = p ^ S₀.card := by
  rw [Finset.sum_filter]
  have hrw : ∀ S : α → Bool,
      (if ∀ a ∈ S₀, S a = true then bernoulliWeight p S else 0) =
        ∏ a : α, if a ∈ S₀ then (if S a then p else 0) else (if S a then p else 1 - p) := by
    intro S
    split_ifs with hS
    · refine Finset.prod_congr rfl fun a _ => ?_
      by_cases ha : a ∈ S₀ <;> simp [ha, hS]
    · push Not at hS
      rcases hS with ⟨a₀, ha₀, hSa₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀, hSa₀])
  simp_rw [hrw]
  rw [show (∑ S : α → Bool, ∏ a : α,
        if a ∈ S₀ then (if S a = true then p else 0) else (if S a = true then p else 1 - p)) =
      ∏ a : α, ∑ b : Bool,
        if a ∈ S₀ then (if b = true then p else 0) else (if b = true then p else 1 - p) from
    (Fintype.prod_sum fun a (b : Bool) =>
      if a ∈ S₀ then (if b = true then p else 0) else (if b = true then p else 1 - p)).symm]
  have hcol : ∀ a : α,
      ∑ b : Bool, (if a ∈ S₀ then (if b then p else 0) else (if b then p else 1 - p)) =
        if a ∈ S₀ then p else 1 := by
    intro a
    by_cases ha : a ∈ S₀ <;> simp [ha]
  simp_rw [hcol]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma bernoulli_pair_filter_all_true {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (S₀ : Finset α) (T₀ : Finset β) (pX pY : ℝ)
    [d : DecidablePred fun S : (α → Bool) × (β → Bool) =>
      (∀ u ∈ S₀, S.1 u = true) ∧ (∀ v ∈ T₀, S.2 v = true)] :
    ∑ S ∈ @Finset.filter _ _ d Finset.univ, bernoulliWeight pX S.1 * bernoulliWeight pY S.2 =
      pX ^ S₀.card * pY ^ T₀.card := by
  have hX := bernoulli_sum_filter_all_true S₀ pX
  have hY := bernoulli_sum_filter_all_true T₀ pY
  rw [Finset.sum_filter] at hX hY ⊢
  rw [Fintype.sum_prod_type, ← hX, ← hY, Finset.sum_mul]
  refine Finset.sum_congr rfl fun SX _ => ?_
  by_cases hx : ∀ u ∈ S₀, SX u = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hx h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun SY _ => ?_
    by_cases hy : ∀ v ∈ T₀, SY v = true
    · rw [ite_eq_left_iff.mpr fun h => absurd ⟨hx, hy⟩ h,
        ite_eq_left_iff.mpr fun h => absurd hy h]
    · rw [ite_eq_right_iff.mpr fun h => absurd h.2 hy,
        ite_eq_right_iff.mpr fun h => absurd h hy, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hx, zero_mul]
    exact Finset.sum_eq_zero fun SY _ => ite_eq_right_iff.mpr fun h => absurd h.1 hx

private lemma bernoulli_sum_indicator {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (a : α) :
    ∑ S : α → Bool, bernoulliWeight p S * (if S a then (1 : ℝ) else 0) = p := by
  have h := bernoulli_sum_filter_all_true ({a} : Finset α) p
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one,
    Finset.sum_filter] at h
  simpa only [mul_ite, mul_one, mul_zero] using h

private lemma bernoulli_sum_pair {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (a b : α) :
    ∑ S : α → Bool, bernoulliWeight p S *
        ((if S a then (1 : ℝ) else 0) * (if S b then (1 : ℝ) else 0)) =
      if a = b then p else p ^ 2 := by
  have h := bernoulli_sum_filter_all_true ({a, b} : Finset α) p
  rw [Finset.sum_filter] at h
  have hlhs : ∑ S : α → Bool, bernoulliWeight p S *
      ((if S a then (1 : ℝ) else 0) * (if S b then (1 : ℝ) else 0)) =
      ∑ S : α → Bool, if ∀ x ∈ ({a, b} : Finset α), S x = true then bernoulliWeight p S else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    cases Sa : S a <;> cases Sb : S b <;> simp [Sa, Sb]
  rw [hlhs, h]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Finset.card_pair hab]

lemma bernoulli_sum_card {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S : α → Bool, bernoulliWeight p S *
        ((Finset.univ.filter fun a : α => S a = true).card : ℝ) =
      p * (Fintype.card α : ℝ) := by
  have hrw : ∀ S : α → Bool,
      ((Finset.univ.filter fun a : α => S a = true).card : ℝ) =
        ∑ a : α, if S a then (1 : ℝ) else 0 := by
    intro S; rw [Finset.card_filter, Nat.cast_sum]; simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [hrw, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [bernoulli_sum_indicator, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma bernoulli_sum_card_var {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S : α → Bool, bernoulliWeight p S *
        (((Finset.univ.filter fun a : α => S a = true).card : ℝ) - p * (Fintype.card α : ℝ)) ^ 2 =
      p * (1 - p) * (Fintype.card α : ℝ) := by
  let c : (α → Bool) → ℝ := fun S => (Finset.univ.filter fun a : α => S a = true).card
  set μ : ℝ := p * (Fintype.card α : ℝ)
  have hsq : ∑ S : α → Bool, bernoulliWeight p S * (c S) ^ 2 =
      p * (1 - p) * (Fintype.card α : ℝ) + μ ^ 2 := by
    have hc_eq : ∀ S, c S = ∑ a : α, if S a then (1 : ℝ) else 0 := by
      intro S
      simp only [c, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    calc ∑ S, bernoulliWeight p S * (c S) ^ 2
        = ∑ a : α, ∑ b : α, ∑ S : α → Bool, bernoulliWeight p S *
            ((if S a then (1 : ℝ) else 0) * (if S b then (1 : ℝ) else 0)) := by
          trans ∑ S : α → Bool, ∑ a : α, ∑ b : α, bernoulliWeight p S *
              ((if S a then (1 : ℝ) else 0) * (if S b then (1 : ℝ) else 0))
          · refine Finset.sum_congr rfl fun S _ => ?_
            rw [hc_eq S, sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : α, ∑ b : α, if a = b then p else p ^ 2 := by
          simp_rw [bernoulli_sum_pair]
      _ = ∑ a : α, (p + ((Fintype.card α : ℝ) - 1) * p ^ 2) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : α => a = b)]
          have hf1 : Finset.univ.filter (fun b : α => a = b) = {a} := by
            ext b; simp [eq_comm]
          have hf2 : Finset.univ.filter (fun b : α => a ≠ b) = Finset.univ.erase a := by
            ext b; simp [ne_comm]
          have h1 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨a⟩
          rw [hf1, hf2]
          simp only [Finset.sum_singleton, ↓reduceIte]
          have h2 : ∑ b ∈ Finset.univ.erase a, (if a = b then p else p ^ 2) =
              ((Finset.univ.erase a).card : ℝ) * p ^ 2 := by
            rw [Finset.sum_congr rfl fun b hb => ite_eq_right_iff.mpr fun h =>
              absurd h.symm (Finset.ne_of_mem_erase hb)]
            simp
          rw [h2, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Nat.cast_sub h1,
            Nat.cast_one]
      _ = p * (1 - p) * (Fintype.card α : ℝ) + μ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp only [μ]; ring
  have hexp : ∀ S : α → Bool,
      bernoulliWeight p S * (c S - μ) ^ 2 =
        bernoulliWeight p S * (c S) ^ 2 - 2 * μ * (bernoulliWeight p S * c S) +
          μ ^ 2 * bernoulliWeight p S := fun S => by ring
  rw [show (∑ S : α → Bool, bernoulliWeight p S * (((Finset.univ.filter fun a : α => S a = true).card : ℝ) - μ) ^ 2) =
      ∑ S : α → Bool, (bernoulliWeight p S * (c S) ^ 2 - 2 * μ * (bernoulliWeight p S * c S) + μ ^ 2 * bernoulliWeight p S) from
    Finset.sum_congr rfl fun S _ => hexp S]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsq, bernoulli_sum_card, bernoulli_sum_eq_one]
  ring

private lemma weighted_chebyshev {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) (t : ℝ)
    [DecidablePred fun x => t ≤ |f x|]
    (hw : ∀ x, 0 ≤ w x) (ht : 0 < t) :
    (∑ x ∈ Finset.univ.filter (fun x => t ≤ |f x|), w x) ≤
      (∑ x, w x * (f x) ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos ht), Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs with hx
  · have hsq : t ^ 2 ≤ (f x) ^ 2 := by
      rw [← sq_abs (f x)]
      exact sq_le_sq' (by linarith) hx
    exact mul_le_mul_of_nonneg_left hsq (hw x)
  · exact mul_nonneg (hw x) (sq_nonneg _)

/-- Uniform empirical distribution of a length-`l` column on a finite type. -/
noncomputable def empDist {α : Type*} [DecidableEq α] {l : ℕ}
    (col : Fin l → α) (a : α) : ℝ :=
  ((Finset.univ.filter fun i : Fin l => col i = a).card : ℝ) / (l : ℝ)

private lemma empDist_isProbDist {α : Type*} [Fintype α] [DecidableEq α] {l : ℕ}
    (hl : 1 ≤ l) (col : Fin l → α) : IsProbDist (empDist col) := by
  refine ⟨fun a => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  simp only [empDist, ← Finset.sum_div, ← Nat.cast_sum]
  have hsum : ∑ a : α, (Finset.univ.filter fun i : Fin l => col i = a).card = l := by
    rw [← Finset.card_biUnion]
    · have : Finset.univ.biUnion (fun a : α => Finset.univ.filter fun i : Fin l => col i = a) =
          Finset.univ := by ext i; simp
      simp [this]
    · intro a _ b _ hab
      simp only [Function.onFun, Finset.disjoint_left]
      intro i ha hb
      simp only [Finset.mem_filter] at ha hb
      exact hab (ha.2.symm.trans hb.2)
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma empDist_pair_sum {k l : ℕ} (col : Fin l → Alpha k) (x : Fin k → Bool) :
    empDist col (x, false) + empDist col (x, true) =
      ((Finset.univ.filter fun i : Fin l => (col i).1 = x).card : ℝ) / (l : ℝ) := by
  simp only [empDist, ← add_div, ← Nat.cast_add]
  congr 2
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hi : col i with
    | mk y b => cases b <;> simp
  · rw [Finset.disjoint_left]
    intro i h0 h1
    simp only [Finset.mem_filter] at h0 h1
    have := h0.2.symm.trans h1.2
    simp at this

/-- An ordered list of `l` words in `(Alpha k)^m` is empirically `η`-regular if all but at most
    `η * m` coordinates have an `η`-regular empirical symbol distribution. -/
noncomputable def IsEmpRegularList {k m l : ℕ} (η : ℝ) (L : Fin l → Fin m → Alpha k) : Prop :=
  open Classical in
  ((Finset.univ.filter fun c : Fin m =>
    ¬ IsRegularDist η (empDist fun i : Fin l => L i c)).card : ℝ) ≤ η * (m : ℝ)

private lemma card_pi_subset_bound {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (S : ι → Finset α) [DecidablePred fun f : ι → α => ∀ i, f i ∈ S i] :
    (Finset.univ.filter fun f : ι → α => ∀ i, f i ∈ S i).card = ∏ i : ι, (S i).card := by
  have heq : (Finset.univ.filter fun f : ι → α => ∀ i, f i ∈ S i) =
      Fintype.piFinset S := by
    ext f; rw [Finset.mem_filter, Fintype.mem_piFinset]; simp
  rw [heq, Fintype.card_piFinset]

private lemma union_bound_bernoulli {α ι : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (P : (α → Bool) → Prop) [DecidablePred P]
    (T : Finset ι) (Q : ι → (α → Bool) → Prop) [∀ i, DecidablePred (Q i)]
    (hcov : ∀ S, P S → ∃ i ∈ T, Q i S) :
    ∑ S ∈ Finset.univ.filter P, bernoulliWeight p S ≤
      ∑ i ∈ T, ∑ S ∈ Finset.univ.filter (Q i), bernoulliWeight p S := by
  have hsub : Finset.univ.filter P ⊆ T.biUnion (fun i => Finset.univ.filter (Q i)) := by
    intro S hS
    rcases hcov S (Finset.mem_filter.mp hS).2 with ⟨i, hi, hQ⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ =>
    bernoulliWeight_nonneg hp0 hp1 S).trans
    (sum_biUnion_le_sum_nonneg T _ fun S => bernoulliWeight_nonneg hp0 hp1 S)

/-- Bernoulli weight of `SX` containing an injective empirically irregular `l`-list. -/
noncomputable def regularFailProb (k : ℕ) (β η : ℝ) (l m : ℕ) : ℝ :=
  open Classical in
  ∑ SX ∈ Finset.univ.filter (fun SX : (Fin m → Alpha k) → Bool =>
      ∃ L : Fin l → Fin m → Alpha k,
        Function.Injective L ∧ (∀ i, SX (L i) = true) ∧ ¬ IsEmpRegularList η L),
    bernoulliWeight ((2 : ℝ) ^ ((β - (k + 1 : ℝ)) * (m : ℝ))) SX

/-- Lemma 5 (Section 3.2): explicit `ε'-m₀` form. -/
theorem lemma_regular (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (β : ℝ) (hβ0 : 0 < β) (hβK : β < (k + 1 : ℝ))
    (hηk : β + 4 < η ^ 2 * (k : ℝ) / 2) :
    ∃ l₀ : ℕ, 1 ≤ l₀ ∧ ∀ l : ℕ, l₀ ≤ l →
      ∀ ε' : ℝ, 0 < ε' → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
        open Classical in
        (∑ SX ∈ Finset.univ.filter (fun SX : (Fin m → Alpha k) → Bool =>
            ∃ L : Fin l → Fin m → Alpha k,
              Function.Injective L ∧ (∀ i, SX (L i) = true) ∧ ¬ IsEmpRegularList η L),
          bernoulliWeight ((2 : ℝ) ^ ((β - (k + 1 : ℝ)) * (m : ℝ))) SX) ≤ ε' := by
  have _ := hk
  have _ := hβ0
  refine ⟨2 ^ k + 2, by have := Nat.one_le_two_pow (n := k); omega, fun l hl => ?_⟩
  have hl1 : 1 ≤ l := by have := Nat.one_le_two_pow (n := k); omega
  have hcol_exp : ∀ m : ℕ, regularFailProb k β η l m ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    unfold regularFailProb
    set K : ℝ := (k + 1 : ℝ)
    set p : ℝ := (2 : ℝ) ^ ((β - K) * (m : ℝ))
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    let badL : Finset (Fin l → Fin m → Alpha k) :=
      Finset.univ.filter fun L => ¬ IsEmpRegularList η L
    have hub : ∑ SX ∈ Finset.univ.filter (fun SX : (Fin m → Alpha k) → Bool =>
          ∃ L : Fin l → Fin m → Alpha k,
            Function.Injective L ∧ (∀ i, SX (L i) = true) ∧ ¬ IsEmpRegularList η L),
          bernoulliWeight p SX ≤
        (badL.card : ℝ) * p ^ l := by
      have h1 := union_bound_bernoulli p hp0 hp1
        (fun SX => ∃ L : Fin l → Fin m → Alpha k,
          Function.Injective L ∧ (∀ i, SX (L i) = true) ∧ ¬ IsEmpRegularList η L)
        (badL.filter Function.Injective)
        (fun L SX => ∀ u ∈ Finset.univ.image L, SX u = true)
        (by
          rintro SX ⟨L, hinj, hSX, hirr⟩
          refine ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hirr⟩, hinj⟩, ?_⟩
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          exact hSX i)
      refine h1.trans ?_
      have hterm : ∑ L ∈ badL.filter Function.Injective,
          ∑ SX ∈ Finset.univ.filter (fun SX : (Fin m → Alpha k) → Bool =>
            ∀ u ∈ Finset.univ.image L, SX u = true), bernoulliWeight p SX =
          ∑ _L ∈ badL.filter Function.Injective, p ^ l := by
        refine Finset.sum_congr rfl fun L hL => ?_
        convert bernoulli_sum_filter_all_true (Finset.univ.image L) p using 1
        rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hL).2, Finset.card_fin]
      rw [hterm, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (pow_nonneg hp0 l)
    let badCol : Finset (Fin l → Alpha k) :=
      Finset.univ.filter fun col => ¬ IsRegularDist η (empDist col)
    set A : ℝ := (2 : ℝ) ^ (k + 1)
    have hA_pos : 0 < A := by positivity
    set q : ℝ := (2 : ℝ) ^ ((2 ^ k : ℝ) + (l : ℝ) - η * (l : ℝ) * (k : ℝ) / 2)
    have hbadCol_le : (badCol.card : ℝ) ≤ A ^ l * q := by
      let goodPairs : Finset (Finset (Fin k → Bool) × Finset (Fin l)) :=
        Finset.univ.filter fun HI =>
          (HI.1.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) ∧ η * (l : ℝ) < (HI.2.card : ℝ)
      have hcov : badCol ⊆ goodPairs.biUnion (fun HI =>
          Finset.univ.filter fun col : Fin l → Alpha k => ∀ i ∈ HI.2, (col i).1 ∈ HI.1) := by
        intro col hcol
        have hirr := (Finset.mem_filter.mp hcol).2
        have hprob := empDist_isProbDist hl1 col
        have hgt : η < ∑ x ∈ Finset.univ.filter (fun x : Fin k → Bool =>
            (2 : ℝ) ^ (-(k : ℝ) / 2) < empDist col (x, false) + empDist col (x, true)),
            (empDist col (x, false) + empDist col (x, true)) := by
          unfold IsRegularDist at hirr
          push Not at hirr
          exact hirr hprob
        let H := Finset.univ.filter fun x : Fin k → Bool =>
          (2 : ℝ) ^ (-(k : ℝ) / 2) < empDist col (x, false) + empDist col (x, true)
        let I := Finset.univ.filter fun i : Fin l => (col i).1 ∈ H
        have hH_card : (H.card : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
          have hlow : (H.card : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤
              ∑ x ∈ H, (empDist col (x, false) + empDist col (x, true)) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
          have htop : ∑ x ∈ H, (empDist col (x, false) + empDist col (x, true)) ≤ 1 := by
            calc _ ≤ ∑ x : Fin k → Bool, (empDist col (x, false) + empDist col (x, true)) :=
                  Finset.sum_le_univ_sum_of_nonneg fun x =>
                    add_nonneg (hprob.1 _) (hprob.1 _)
              _ = 1 := by
                  have := hprob.2
                  rw [Fintype.sum_prod_type] at this
                  simpa [Fintype.sum_bool, add_comm] using this
          have hle1 : (H.card : ℝ) * (2 : ℝ) ^ (-(k : ℝ) / 2) ≤ 1 := hlow.trans htop
          rw [show -(k : ℝ) / 2 = -((k : ℝ) / 2) by ring, Real.rpow_neg (by norm_num),
            ← div_eq_mul_inv, div_le_one (by positivity)] at hle1
          exact hle1
        have hI_card : η * (l : ℝ) < (I.card : ℝ) := by
          have hsum_eq : ∑ x ∈ H, (empDist col (x, false) + empDist col (x, true)) =
              (I.card : ℝ) / (l : ℝ) := by
            simp_rw [empDist_pair_sum, ← Finset.sum_div, ← Nat.cast_sum]
            congr 2
            rw [← Finset.card_biUnion]
            · congr 1; ext i; simp [I]
            · intro a _ b _ hab
              simp only [Function.onFun, Finset.disjoint_left]
              intro i ha hb
              exact hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb).2)
          rw [hsum_eq, lt_div_iff₀ (Nat.cast_pos.mpr hl1)] at hgt
          exact hgt
        refine Finset.mem_biUnion.mpr ⟨(H, I), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_card, hI_card⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => (Finset.mem_filter.mp hi).2⟩⟩
      have hcard_one : ∀ HI ∈ goodPairs,
          ((Finset.univ.filter fun col : Fin l → Alpha k => ∀ i ∈ HI.2, (col i).1 ∈ HI.1).card : ℝ) ≤
            A ^ l * (2 : ℝ) ^ (-(η * (l : ℝ) * (k : ℝ) / 2)) := by
        rintro ⟨H, I⟩ hHI
        rcases (Finset.mem_filter.mp hHI).2 with ⟨hH_card, hI_card⟩
        let S : Fin l → Finset (Alpha k) := fun i =>
          if i ∈ I then Finset.univ.filter (fun u : Alpha k => u.1 ∈ H) else Finset.univ
        have heq : (Finset.univ.filter fun col : Fin l → Alpha k => ∀ i ∈ I, (col i).1 ∈ H) =
            Finset.univ.filter (fun col => ∀ i, col i ∈ S i) := by
          ext col; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, S]
          constructor
          · intro h i; by_cases hi : i ∈ I
            · simp only [hi, ↓reduceIte]; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h i hi⟩
            · simp [hi]
          · intro h i hi; have h' := h i; simp only [hi, ↓reduceIte] at h'
            exact (Finset.mem_filter.mp h').2
        have hScard : ∀ i ∈ I, ((Finset.univ.filter (fun u : Alpha k => u.1 ∈ H)).card : ℝ) ≤
            A * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
          intro i _
          have hbij : (Finset.univ.filter (fun u : Alpha k => u.1 ∈ H)) =
              H ×ˢ (Finset.univ : Finset Bool) := by ext ⟨x, b⟩; simp
          rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.cast_mul,
            Nat.cast_ofNat]
          calc (H.card : ℝ) * 2 ≤ (2 : ℝ) ^ ((k : ℝ) / 2) * 2 := by gcongr
            _ = A * (2 : ℝ) ^ (-(k : ℝ) / 2) := by
                simp only [A, pow_succ, ← Real.rpow_natCast (2 : ℝ) k]
                rw [mul_comm ((2 : ℝ) ^ (k : ℝ)) 2, mul_assoc, ← Real.rpow_add (by norm_num)]
                ring_nf
        rw [heq, card_pi_subset_bound S, Nat.cast_prod]
        calc ∏ i : Fin l, ((S i).card : ℝ)
            ≤ ∏ i : Fin l, (if i ∈ I then A * (2 : ℝ) ^ (-(k : ℝ) / 2) else A) := by
              refine prod_le_prod_nonneg Finset.univ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
              simp only [S]
              split_ifs with hi
              · exact hScard i hi
              · simp [A, pow_succ]
          _ = ∏ i : Fin l, (A * if i ∈ I then (2 : ℝ) ^ (-(k : ℝ) / 2) else 1) := by
              refine Finset.prod_congr rfl fun i _ => by split_ifs <;> ring
          _ = A ^ l * ((2 : ℝ) ^ (-(k : ℝ) / 2)) ^ I.card := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
                Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
                Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ ≤ A ^ l * (2 : ℝ) ^ (-(η * (l : ℝ) * (k : ℝ) / 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hA_pos.le l)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
              nlinarith
      have hgp_card : (goodPairs.card : ℝ) ≤ (2 : ℝ) ^ ((2 ^ k : ℝ) + (l : ℝ)) := by
        have h1 : goodPairs.card ≤ Fintype.card (Finset (Fin k → Bool) × Finset (Fin l)) :=
          Finset.card_le_univ _
        have h2 : (Fintype.card (Finset (Fin k → Bool) × Finset (Fin l)) : ℝ) =
            (2 : ℝ) ^ ((2 ^ k : ℝ) + (l : ℝ)) := by
          simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
          congr 1
          exact_mod_cast (Real.rpow_natCast (2 : ℝ) (2 ^ k)).symm
        exact (Nat.cast_le.mpr h1).trans_eq h2
      calc (badCol.card : ℝ)
          ≤ ∑ HI ∈ goodPairs, ((Finset.univ.filter fun col : Fin l → Alpha k =>
              ∀ i ∈ HI.2, (col i).1 ∈ HI.1).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _HI ∈ goodPairs, A ^ l * (2 : ℝ) ^ (-(η * (l : ℝ) * (k : ℝ) / 2)) :=
            Finset.sum_le_sum hcard_one
        _ = (goodPairs.card : ℝ) * (A ^ l * (2 : ℝ) ^ (-(η * (l : ℝ) * (k : ℝ) / 2))) := by simp
        _ ≤ (2 : ℝ) ^ ((2 ^ k : ℝ) + (l : ℝ)) * (A ^ l * (2 : ℝ) ^ (-(η * (l : ℝ) * (k : ℝ) / 2))) := by
            gcongr
        _ = A ^ l * q := by
            have hq_eq : q = (2 : ℝ) ^ ((2 ^ k : ℝ) + (l : ℝ)) *
                (2 : ℝ) ^ (-(η * (l : ℝ) * (k : ℝ) / 2)) := by
              simp only [q]; rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
            rw [hq_eq]; ring
    have hq_le_one : q ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      have hηk_gt : 4 < η ^ 2 * (k : ℝ) / 2 := by linarith
      have h2k_le : (2 ^ k : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast hl
      nlinarith
    have hbadL_le : (badL.card : ℝ) ≤
        (A ^ l) ^ m * (2 : ℝ) ^ m * q ^ (η * (m : ℝ)) := by
      let bigC : Finset (Finset (Fin m)) :=
        Finset.univ.filter fun C => η * (m : ℝ) < (C.card : ℝ)
      let badArr : Finset (Fin m → Fin l → Alpha k) :=
        Finset.univ.filter fun L => η * (m : ℝ) < ((Finset.univ.filter fun c => L c ∈ badCol).card : ℝ)
      have hcard_swap : badL.card = badArr.card := by
        refine Finset.card_bij (fun L _ => Function.swap L) ?_ ?_ ?_
        · intro L hL
          have hirr := (Finset.mem_filter.mp hL).2
          unfold IsEmpRegularList at hirr
          push Not at hirr
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [badCol, Function.swap] using hirr⟩
        · intro L₁ _ L₂ _ h
          funext i c; exact congrFun (congrFun h c) i
        · intro L' hL'
          refine ⟨Function.swap L', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          have h := (Finset.mem_filter.mp hL').2
          unfold IsEmpRegularList
          push Not
          simpa [badCol, Function.swap] using h
      rw [hcard_swap]
      have hcov : badArr ⊆ bigC.biUnion (fun C =>
          Finset.univ.filter fun L : Fin m → Fin l → Alpha k => ∀ c ∈ C, L c ∈ badCol) := by
        intro L hL
        exact Finset.mem_biUnion.mpr ⟨Finset.univ.filter (fun c => L c ∈ badCol),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hL).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc => (Finset.mem_filter.mp hc).2⟩⟩
      have hcard_one : ∀ C ∈ bigC,
          ((Finset.univ.filter fun L : Fin m → Fin l → Alpha k => ∀ c ∈ C, L c ∈ badCol).card : ℝ) ≤
            (A ^ l) ^ m * q ^ (η * (m : ℝ)) := by
        intro C hC
        have hCgt := (Finset.mem_filter.mp hC).2
        let S : Fin m → Finset (Fin l → Alpha k) := fun c => if c ∈ C then badCol else Finset.univ
        have heq : (Finset.univ.filter fun L : Fin m → Fin l → Alpha k => ∀ c ∈ C, L c ∈ badCol) =
            Finset.univ.filter (fun L => ∀ c, L c ∈ S c) := by
          ext L; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, S]
          constructor
          · intro h c; by_cases hc : c ∈ C <;> simp [hc, h]
          · intro h c hc; have h' := h c; simpa [hc] using h'
        rw [heq, card_pi_subset_bound S, Nat.cast_prod]
        calc ∏ c : Fin m, ((S c).card : ℝ)
            ≤ ∏ c : Fin m, (A ^ l * if c ∈ C then q else 1) := by
              refine prod_le_prod_nonneg Finset.univ (fun _ _ => Nat.cast_nonneg _) fun c _ => ?_
              simp only [S]
              split_ifs with hc
              · exact hbadCol_le
              · simp [A, pow_succ]
          _ = (A ^ l) ^ m * q ^ C.card := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
                Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
                Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ ≤ (A ^ l) ^ m * q ^ (η * (m : ℝ)) := by
              gcongr
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hq_le_one hCgt.le
      calc (badArr.card : ℝ)
          ≤ ∑ C ∈ bigC, ((Finset.univ.filter fun L : Fin m → Fin l → Alpha k =>
              ∀ c ∈ C, L c ∈ badCol).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _C ∈ bigC, (A ^ l) ^ m * q ^ (η * (m : ℝ)) := Finset.sum_le_sum hcard_one
        _ = (bigC.card : ℝ) * ((A ^ l) ^ m * q ^ (η * (m : ℝ))) := by simp
        _ ≤ (2 : ℝ) ^ m * ((A ^ l) ^ m * q ^ (η * (m : ℝ))) := by
            gcongr
            exact_mod_cast (Finset.card_le_univ bigC).trans_eq (by simp)
        _ = (A ^ l) ^ m * (2 : ℝ) ^ m * q ^ (η * (m : ℝ)) := by ring
    have hexp_neg : β * (l : ℝ) + 1 + η * ((2 ^ k : ℝ) + (l : ℝ) - η * (l : ℝ) * (k : ℝ) / 2) ≤ -1 := by
      have h2k_le : (2 ^ k : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast hl
      have h2k_nn : (0 : ℝ) ≤ (2 ^ k : ℝ) := by positivity
      have hgap : (7 / 2 : ℝ) < η ^ 2 * (k : ℝ) / 2 - β - η := by linarith
      nlinarith
    have hcombine : (A ^ l) ^ m * (2 : ℝ) ^ m * q ^ (η * (m : ℝ)) * p ^ l =
        (2 : ℝ) ^ ((m : ℝ) * (β * (l : ℝ) + 1 +
          η * ((2 ^ k : ℝ) + (l : ℝ) - η * (l : ℝ) * (k : ℝ) / 2))) := by
      have hAp : (A ^ l) ^ m * p ^ l = (2 : ℝ) ^ ((m : ℝ) * (β * (l : ℝ))) := by
        have h1 : (A ^ l) ^ m = (2 : ℝ) ^ (K * (l : ℝ) * (m : ℝ)) := by
          simp only [A, ← pow_mul, K]
          rw [← Real.rpow_natCast (2 : ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have h2 : p ^ l = (2 : ℝ) ^ ((β - K) * (m : ℝ) * (l : ℝ)) := by
          simp only [p, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h1, h2, ← Real.rpow_add (by norm_num)]; congr 1; ring
      have h2m : (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
      have hqpow : q ^ (η * (m : ℝ)) =
          (2 : ℝ) ^ ((m : ℝ) * (η * ((2 ^ k : ℝ) + (l : ℝ) - η * (l : ℝ) * (k : ℝ) / 2))) := by
        simp only [q]
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      calc (A ^ l) ^ m * (2 : ℝ) ^ m * q ^ (η * (m : ℝ)) * p ^ l
          = ((A ^ l) ^ m * p ^ l) * (2 : ℝ) ^ m * q ^ (η * (m : ℝ)) := by ring
        _ = (2 : ℝ) ^ ((m : ℝ) * (β * (l : ℝ))) * (2 : ℝ) ^ (m : ℝ) *
              (2 : ℝ) ^ ((m : ℝ) * (η * ((2 ^ k : ℝ) + (l : ℝ) - η * (l : ℝ) * (k : ℝ) / 2))) := by
            rw [hAp, h2m, hqpow]
        _ = _ := by
            rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; ring
    calc _ ≤ (badL.card : ℝ) * p ^ l := hub
      _ ≤ (A ^ l) ^ m * (2 : ℝ) ^ m * q ^ (η * (m : ℝ)) * p ^ l := by gcongr
      _ = (2 : ℝ) ^ ((m : ℝ) * (β * (l : ℝ) + 1 +
            η * ((2 ^ k : ℝ) + (l : ℝ) - η * (l : ℝ) * (k : ℝ) / 2))) := hcombine
      _ ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
      _ = (1 / 2 : ℝ) ^ m := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  intro ε' hε'
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / ε')
  refine ⟨m₀, fun m hm => ?_⟩
  have hle := hcol_exp m
  have hpow : (1 / 2 : ℝ) ^ m ≤ ε' := by
    rw [one_div, inv_pow]
    have hm1 : 1 / ε' < (m : ℝ) := lt_of_lt_of_le hm₀ (by exact_mod_cast hm)
    have hlt : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    rw [inv_le_comm₀ (by positivity) hε']
    linarith [show ε'⁻¹ = 1 / ε' from (one_div ε').symm]
  exact hle.trans hpow

/-- Lemma 5 (Section 3.2): `Filter.Tendsto` form. -/
theorem lemma_regular_tendsto (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 2)
    (β : ℝ) (hβ0 : 0 < β) (hβK : β < (k + 1 : ℝ))
    (hηk : β + 4 < η ^ 2 * (k : ℝ) / 2) :
    ∃ l₀ : ℕ, 1 ≤ l₀ ∧ ∀ l : ℕ, l₀ ≤ l →
      Filter.Tendsto (regularFailProb k β η l) Filter.atTop (nhds 0) := by
  obtain ⟨l₀, hl₀, hreg⟩ := lemma_regular k hk η hη0 hη1 β hβ0 hβK hηk
  refine ⟨l₀, hl₀, fun l hl => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m₀, hm₀⟩ := hreg l hl (ε / 2) (by linarith)
  refine ⟨m₀, fun m hm => ?_⟩
  have hnn : 0 ≤ regularFailProb k β η l m := by
    refine Finset.sum_nonneg fun SX _ => bernoulliWeight_nonneg (by positivity) ?_ SX
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  unfold regularFailProb at *
  have hne := hm₀ m hm
  linarith

/-- Joint Bernoulli edge mean on a finite bipartite graph. -/
lemma bernoulli_edge_mean {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (adj : α → β → Prop) [DecidableRel adj] (pX pY : ℝ) :
    ∑ SX : α → Bool, ∑ SY : β → Bool, bernoulliWeight pX SX * bernoulliWeight pY SY *
        ((Finset.univ.filter fun e : α × β => SX e.1 = true ∧ SY e.2 = true ∧ adj e.1 e.2).card : ℝ) =
      pX * pY * ((Finset.univ.filter fun e : α × β => adj e.1 e.2).card : ℝ) := by
  let E : Finset (α × β) := Finset.univ.filter fun e => adj e.1 e.2
  have hrw : ∀ (SX : α → Bool) (SY : β → Bool),
      ((Finset.univ.filter fun e : α × β => SX e.1 = true ∧ SY e.2 = true ∧ adj e.1 e.2).card : ℝ) =
        ∑ e ∈ E, (if SX e.1 then (1 : ℝ) else 0) * (if SY e.2 then (1 : ℝ) else 0) := by
    intro SX SY
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases ha : adj e.1 e.2 <;> cases SX e.1 <;> cases SY e.2 <;> simp [ha]
  simp_rw [hrw]
  trans ∑ e ∈ E, ∑ SX : α → Bool, ∑ SY : β → Bool,
      (bernoulliWeight pX SX * (if SX e.1 then (1 : ℝ) else 0)) *
      (bernoulliWeight pY SY * (if SY e.2 then (1 : ℝ) else 0))
  · calc ∑ SX, ∑ SY, bernoulliWeight pX SX * bernoulliWeight pY SY * ∑ e ∈ E, _
        = ∑ SX, ∑ e ∈ E, ∑ SY, bernoulliWeight pX SX * bernoulliWeight pY SY *
            ((if SX e.1 then (1 : ℝ) else 0) * (if SY e.2 then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun SX _ => by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ e ∈ E, ∑ SX, ∑ SY, _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun SX _ =>
            Finset.sum_congr rfl fun SY _ => by ring
  · have hE : ∀ e ∈ E,
        ∑ SX : α → Bool, ∑ SY : β → Bool,
          (bernoulliWeight pX SX * (if SX e.1 then (1 : ℝ) else 0)) *
          (bernoulliWeight pY SY * (if SY e.2 then (1 : ℝ) else 0)) = pX * pY := by
      intro e _
      simp_rw [← Finset.mul_sum, bernoulli_sum_indicator, ← Finset.sum_mul,
        bernoulli_sum_indicator]
    rw [Finset.sum_congr rfl hE, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Joint Bernoulli edge variance bound on a biregular finite bipartite graph. -/
lemma bernoulli_edge_var_le {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (adj : α → β → Prop) [DecidableRel adj] (DX DY : ℕ)
    (hDX : ∀ a : α, (Finset.univ.filter fun b : β => adj a b).card = DX)
    (hDY : ∀ b : β, (Finset.univ.filter fun a : α => adj a b).card = DY)
    {pX pY : ℝ} (hpX0 : 0 ≤ pX) (_hpX1 : pX ≤ 1) (hpY0 : 0 ≤ pY) (_hpY1 : pY ≤ 1) :
    let E := Finset.univ.filter fun e : α × β => adj e.1 e.2
    let μE := pX * pY * (E.card : ℝ)
    ∑ SX : α → Bool, ∑ SY : β → Bool, bernoulliWeight pX SX * bernoulliWeight pY SY *
        (((Finset.univ.filter fun e : α × β =>
            SX e.1 = true ∧ SY e.2 = true ∧ adj e.1 e.2).card : ℝ) - μE) ^ 2 ≤
      μE + pX * pY ^ 2 * (E.card : ℝ) * (DX : ℝ) + pX ^ 2 * pY * (E.card : ℝ) * (DY : ℝ) := by
  dsimp only
  let E : Finset (α × β) := Finset.univ.filter fun e => adj e.1 e.2
  set μE : ℝ := pX * pY * (E.card : ℝ)
  let cnt : (α → Bool) → (β → Bool) → ℝ := fun SX SY =>
    (Finset.univ.filter fun e : α × β => SX e.1 = true ∧ SY e.2 = true ∧ adj e.1 e.2).card
  have hcnt : ∀ SX SY, cnt SX SY =
      ∑ e ∈ E, (if SX e.1 then (1 : ℝ) else 0) * (if SY e.2 then (1 : ℝ) else 0) := by
    intro SX SY
    simp only [cnt, E, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases ha : adj e.1 e.2 <;> cases SX e.1 <;> cases SY e.2 <;> simp [ha]
  have hsq : ∑ SX : α → Bool, ∑ SY : β → Bool,
        bernoulliWeight pX SX * bernoulliWeight pY SY * (cnt SX SY) ^ 2 =
      ∑ e₁ ∈ E, ∑ e₂ ∈ E,
        (if e₁.1 = e₂.1 then pX else pX ^ 2) * (if e₁.2 = e₂.2 then pY else pY ^ 2) := by
    calc ∑ SX, ∑ SY, bernoulliWeight pX SX * bernoulliWeight pY SY * (cnt SX SY) ^ 2
        = ∑ SX, ∑ SY, ∑ e₁ ∈ E, ∑ e₂ ∈ E,
            (bernoulliWeight pX SX *
              ((if SX e₁.1 then (1 : ℝ) else 0) * (if SX e₂.1 then (1 : ℝ) else 0))) *
            (bernoulliWeight pY SY *
              ((if SY e₁.2 then (1 : ℝ) else 0) * (if SY e₂.2 then (1 : ℝ) else 0))) := by
          refine Finset.sum_congr rfl fun SX _ => Finset.sum_congr rfl fun SY _ => ?_
          rw [hcnt SX SY, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ => by ring
      _ = ∑ e₁ ∈ E, ∑ e₂ ∈ E, ∑ SX, ∑ SY,
            (bernoulliWeight pX SX *
              ((if SX e₁.1 then (1 : ℝ) else 0) * (if SX e₂.1 then (1 : ℝ) else 0))) *
            (bernoulliWeight pY SY *
              ((if SY e₁.2 then (1 : ℝ) else 0) * (if SY e₂.2 then (1 : ℝ) else 0))) := by
          trans ∑ SX, ∑ e₁ ∈ E, ∑ e₂ ∈ E, ∑ SY,
              (bernoulliWeight pX SX *
                ((if SX e₁.1 then (1 : ℝ) else 0) * (if SX e₂.1 then (1 : ℝ) else 0))) *
              (bernoulliWeight pY SY *
                ((if SY e₁.2 then (1 : ℝ) else 0) * (if SY e₂.2 then (1 : ℝ) else 0)))
          · refine Finset.sum_congr rfl fun SX _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e₁ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
          simp_rw [← Finset.mul_sum, bernoulli_sum_pair, ← Finset.sum_mul, bernoulli_sum_pair]
  have hvar_eq : ∑ SX : α → Bool, ∑ SY : β → Bool,
        bernoulliWeight pX SX * bernoulliWeight pY SY * (cnt SX SY - μE) ^ 2 =
      ∑ e₁ ∈ E, ∑ e₂ ∈ E,
        ((if e₁.1 = e₂.1 then pX else pX ^ 2) * (if e₁.2 = e₂.2 then pY else pY ^ 2) -
          pX ^ 2 * pY ^ 2) := by
    have hexp : ∀ SX SY, bernoulliWeight pX SX * bernoulliWeight pY SY * (cnt SX SY - μE) ^ 2 =
        bernoulliWeight pX SX * bernoulliWeight pY SY * (cnt SX SY) ^ 2 -
          2 * μE * (bernoulliWeight pX SX * bernoulliWeight pY SY * cnt SX SY) +
          μE ^ 2 * (bernoulliWeight pX SX * bernoulliWeight pY SY) := fun _ _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmean := bernoulli_edge_mean adj pX pY
    rw [show ∑ SX, ∑ SY, bernoulliWeight pX SX * bernoulliWeight pY SY * cnt SX SY = μE from hmean]
    have hs1 : ∑ i : α → Bool, bernoulliWeight pX i * ∑ j : β → Bool, bernoulliWeight pY j = 1 := by
      simp_rw [bernoulli_sum_eq_one, mul_one, bernoulli_sum_eq_one]
    rw [hs1, hsq]
    simp only [Finset.sum_const, nsmul_eq_mul, μE]; ring
  rw [hvar_eq]
  calc ∑ e₁ ∈ E, ∑ e₂ ∈ E,
        ((if e₁.1 = e₂.1 then pX else pX ^ 2) * (if e₁.2 = e₂.2 then pY else pY ^ 2) -
          pX ^ 2 * pY ^ 2)
      ≤ ∑ e₁ ∈ E, ∑ e₂ ∈ E,
          ((if e₁ = e₂ then pX * pY else 0) +
           (if e₁.1 = e₂.1 then pX * pY ^ 2 else 0) +
           (if e₁.2 = e₂.2 then pX ^ 2 * pY else 0)) := by
        refine Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun e₂ _ => ?_
        by_cases h1 : e₁.1 = e₂.1 <;> by_cases h2 : e₁.2 = e₂.2
        · have heq : e₁ = e₂ := Prod.ext h1 h2
          simp only [heq, ↓reduceIte]; nlinarith [sq_nonneg pX, sq_nonneg pY]
        · have hne : e₁ ≠ e₂ := fun h => h2 (congrArg Prod.snd h)
          simp only [h1, h2, hne, ↓reduceIte]; nlinarith [sq_nonneg pY]
        · have hne : e₁ ≠ e₂ := fun h => h1 (congrArg Prod.fst h)
          simp only [h1, h2, hne, ↓reduceIte]; nlinarith [sq_nonneg pX]
        · have hne : e₁ ≠ e₂ := fun h => h1 (congrArg Prod.fst h)
          simp only [h1, h2, hne, ↓reduceIte]; linarith
    _ ≤ μE + pX * pY ^ 2 * (E.card : ℝ) * (DX : ℝ) + pX ^ 2 * pY * (E.card : ℝ) * (DY : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
          mul_zero, add_zero]
        have h1 : ∀ e₁ ∈ E, ((E.filter fun e₂ => e₁ = e₂).card : ℝ) * (pX * pY) = pX * pY := by
          intro e₁ he₁
          rw [show (E.filter fun e₂ => e₁ = e₂) = {e₁} by
            ext e₂; rw [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ he₁, h.symm⟩⟩]
          simp
        have h2 : ∀ e₁ ∈ E, (E.filter fun e₂ => e₁.1 = e₂.1).card ≤ DX := by
          intro e₁ _
          rw [← hDX e₁.1]
          refine Finset.card_le_card_of_injOn Prod.snd (fun e₂ he₂ => ?_) (fun x hx y hy hxy => ?_)
          · rcases Finset.mem_filter.mp he₂ with ⟨heE, heq⟩
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, heq ▸ (Finset.mem_filter.mp heE).2⟩
          · exact Prod.ext ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2) hxy
        have h3 : ∀ e₁ ∈ E, (E.filter fun e₂ => e₁.2 = e₂.2).card ≤ DY := by
          intro e₁ _
          rw [← hDY e₁.2]
          refine Finset.card_le_card_of_injOn Prod.fst (fun e₂ he₂ => ?_) (fun x hx y hy hxy => ?_)
          · rcases Finset.mem_filter.mp he₂ with ⟨heE, heq⟩
            rw [Finset.mem_coe, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, heq ▸ (Finset.mem_filter.mp heE).2⟩
          · exact Prod.ext hxy ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
        have hs1 : ∑ e₁ ∈ E, ((E.filter fun e₂ => e₁ = e₂).card : ℝ) * (pX * pY) = μE := by
          rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
        have hs2 : ∑ e₁ ∈ E, ((E.filter fun e₂ => e₁.1 = e₂.1).card : ℝ) * (pX * pY ^ 2) ≤
            pX * pY ^ 2 * (E.card : ℝ) * (DX : ℝ) := by
          calc _ ≤ ∑ _e₁ ∈ E, (DX : ℝ) * (pX * pY ^ 2) :=
                Finset.sum_le_sum fun e₁ he₁ =>
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h2 e₁ he₁)) (by positivity)
            _ = _ := by simp; ring
        have hs3 : ∑ e₁ ∈ E, ((E.filter fun e₂ => e₁.2 = e₂.2).card : ℝ) * (pX ^ 2 * pY) ≤
            pX ^ 2 * pY * (E.card : ℝ) * (DY : ℝ) := by
          calc _ ≤ ∑ _e₁ ∈ E, (DY : ℝ) * (pX ^ 2 * pY) :=
                Finset.sum_le_sum fun e₁ he₁ =>
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h3 e₁ he₁)) (by positivity)
            _ = _ := by simp; ring
        linarith

private lemma card_wordAdj_right {k m : ℕ} (u : Fin m → Alpha k) :
    (Finset.univ.filter fun v : Fin m → Alpha k => wordAdj u v).card = 2 ^ (k * m) := by
  have heq := card_pi_subset_bound (fun c : Fin m => Finset.univ.filter fun a : Alpha k => alphaAdj (u c) a)
  rw [show (Finset.univ.filter fun v : Fin m → Alpha k => wordAdj u v) =
      Finset.univ.filter (fun v : Fin m → Alpha k => ∀ c, v c ∈ Finset.univ.filter fun a : Alpha k => alphaAdj (u c) a) by
    ext v; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, wordAdj]
    exact ⟨fun h c => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h c⟩,
      fun h c => (Finset.mem_filter.mp (h c)).2⟩, heq]
  simp [card_alphaAdj_right, ← pow_mul]

private lemma card_wordAdj_left {k m : ℕ} (v : Fin m → Alpha k) :
    (Finset.univ.filter fun u : Fin m → Alpha k => wordAdj u v).card = 2 ^ (k * m) := by
  rw [← card_wordAdj_right v]
  congr 1
  ext u; rw [Finset.mem_filter, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, wordAdj]
  exact ⟨fun h c => alphaAdj_symm (h c), fun h c => alphaAdj_symm (h c)⟩

private lemma thinnedProductGraph_edgeCount {k m : ℕ} (SX SY : (Fin m → Alpha k) → Bool) :
    (thinnedProductGraph SX SY).edgeCount =
      open Classical in
      (Finset.univ.filter fun e : (Fin m → Alpha k) × (Fin m → Alpha k) =>
        SX e.1 = true ∧ SY e.2 = true ∧ wordAdj e.1 e.2).card := by
  unfold BipGraph.edgeCount thinnedProductGraph
  dsimp only
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hp
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, hp⟩)
  · rintro ⟨⟨u₁, _⟩, ⟨v₁, _⟩⟩ ⟨⟨u₂, _⟩, ⟨v₂, _⟩⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  · rintro ⟨u, v⟩ hp
    rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2 with ⟨hu, hv, hadj⟩
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩

/-- Good thinned-host predicate `(L6)`: both part sizes are within `[1/2, 2]` of their means,
    and the edge count is at least half its mean. -/
def HostOrderCheck {k m : ℕ} (α β : ℝ) (SX SY : (Fin m → Alpha k) → Bool) : Prop :=
  (1 / 2 : ℝ) * (2 : ℝ) ^ (β * (m : ℝ)) ≤
      ((Finset.univ.filter fun u : Fin m → Alpha k => SX u = true).card : ℝ) ∧
  ((Finset.univ.filter fun u : Fin m → Alpha k => SX u = true).card : ℝ) ≤
      2 * (2 : ℝ) ^ (β * (m : ℝ)) ∧
  (1 / 2 : ℝ) * (2 : ℝ) ^ (α * (m : ℝ)) ≤
      ((Finset.univ.filter fun v : Fin m → Alpha k => SY v = true).card : ℝ) ∧
  ((Finset.univ.filter fun v : Fin m → Alpha k => SY v = true).card : ℝ) ≤
      2 * (2 : ℝ) ^ (α * (m : ℝ)) ∧
  (1 / 2 : ℝ) * (2 : ℝ) ^ ((α + β - 1) * (m : ℝ)) ≤
      ((thinnedProductGraph SX SY).edgeCount : ℝ)

private lemma two_rpow_neg_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun m : ℕ => (2 : ℝ) ^ (-(c * (m : ℝ)))) Filter.atTop (nhds 0) := by
  have hr : Filter.Tendsto (fun m : ℕ => ((2 : ℝ) ^ (-c)) ^ m) Filter.atTop (nhds 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine hr.congr fun m => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- `(L6)`: failure probability of `HostOrderCheck` tends to `0` as `m → ∞`. -/
theorem hostOrderCheck_tendsto (k : ℕ) (α β : ℝ)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hαβ : 1 < α + β)
    (hαK : α < (k + 1 : ℝ)) (hβK : β < (k + 1 : ℝ)) :
    Filter.Tendsto (fun m : ℕ =>
      open Classical in
      ∑ SX : (Fin m → Alpha k) → Bool, ∑ SY : (Fin m → Alpha k) → Bool,
        if ¬ HostOrderCheck α β SX SY then
          bernoulliWeight ((2 : ℝ) ^ ((β - (k + 1 : ℝ)) * (m : ℝ))) SX *
            bernoulliWeight ((2 : ℝ) ^ ((α - (k + 1 : ℝ)) * (m : ℝ))) SY
        else 0) Filter.atTop (nhds 0) := by
  set K : ℝ := (k + 1 : ℝ)
  have hbound : ∀ m : ℕ,
      (open Classical in
        ∑ SX : (Fin m → Alpha k) → Bool, ∑ SY : (Fin m → Alpha k) → Bool,
          if ¬ HostOrderCheck α β SX SY then
            bernoulliWeight ((2 : ℝ) ^ ((β - K) * (m : ℝ))) SX *
              bernoulliWeight ((2 : ℝ) ^ ((α - K) * (m : ℝ))) SY
          else 0) ≤
      8 * (2 : ℝ) ^ (-(β * (m : ℝ))) + 8 * (2 : ℝ) ^ (-(α * (m : ℝ))) +
        4 * (2 : ℝ) ^ (-((α + β - 1) * (m : ℝ))) := by
    intro m
    set pX : ℝ := (2 : ℝ) ^ ((β - K) * (m : ℝ))
    set pY : ℝ := (2 : ℝ) ^ ((α - K) * (m : ℝ))
    have hpX0 : 0 ≤ pX := by positivity
    have hpY0 : 0 ≤ pY := by positivity
    have hpX1 : pX ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    have hpY1 : pY ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    set W := Fin m → Alpha k
    have hWcard : (Fintype.card W : ℝ) = (2 : ℝ) ^ (K * (m : ℝ)) := by
      simp only [W, Fintype.card_fun, card_alpha, Fintype.card_fin, ← pow_mul, Nat.cast_pow,
        Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one, K]
    have hμX : pX * (Fintype.card W : ℝ) = (2 : ℝ) ^ (β * (m : ℝ)) := by
      rw [hWcard, ← Real.rpow_add (by norm_num)]; congr 1; ring
    have hμY : pY * (Fintype.card W : ℝ) = (2 : ℝ) ^ (α * (m : ℝ)) := by
      rw [hWcard, ← Real.rpow_add (by norm_num)]; congr 1; ring
    let E : Finset (W × W) := Finset.univ.filter fun e => wordAdj e.1 e.2
    have hEcard : (E.card : ℝ) = (2 : ℝ) ^ (((2 * (k : ℝ) + 1) * (m : ℝ))) := by
      have hc : E.card = ∑ u : W, (Finset.univ.filter fun v : W => wordAdj u v).card := by
        simp only [E, Finset.card_filter, Fintype.sum_prod_type]
      have hc2 : ∑ u : W, (Finset.univ.filter fun v : W => wordAdj u v).card =
          ∑ _u : W, 2 ^ (k * m) := Finset.sum_congr rfl fun u _ => card_wordAdj_right u
      rw [hc2, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hc
      rw [hc, Nat.cast_mul, hWcard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_add (by norm_num), Nat.cast_mul]
      congr 1; simp only [K]; ring
    have hμE : pX * pY * (E.card : ℝ) = (2 : ℝ) ^ ((α + β - 1) * (m : ℝ)) := by
      rw [hEcard, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; simp only [K]; ring
    set μX := (2 : ℝ) ^ (β * (m : ℝ))
    set μY := (2 : ℝ) ^ (α * (m : ℝ))
    set μE := (2 : ℝ) ^ ((α + β - 1) * (m : ℝ))
    have hbadX : ∑ SX : W → Bool, ∑ SY : W → Bool,
        (if μX / 2 ≤ |((Finset.univ.filter fun u => SX u = true).card : ℝ) - μX|
          then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) ≤
        4 * (2 : ℝ) ^ (-(β * (m : ℝ))) := by
      have hfac : ∀ SX : W → Bool,
          ∑ SY : W → Bool, (if μX / 2 ≤ |((Finset.univ.filter fun u => SX u = true).card : ℝ) - μX|
            then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) =
          if μX / 2 ≤ |((Finset.univ.filter fun u => SX u = true).card : ℝ) - μX|
            then bernoulliWeight pX SX else 0 := by
        intro SX; split_ifs
        · rw [← Finset.mul_sum, bernoulli_sum_eq_one, mul_one]
        · simp
      simp_rw [hfac, ← Finset.sum_filter]
      have hch := weighted_chebyshev (Ω := W → Bool) (bernoulliWeight pX)
        (fun SX => ((Finset.univ.filter fun u => SX u = true).card : ℝ) - pX * (Fintype.card W : ℝ))
        (μX / 2) (bernoulliWeight_nonneg hpX0 hpX1) (by positivity)
      rw [bernoulli_sum_card_var, hμX] at hch
      refine hch.trans ?_
      have hle1 : pX * (1 - pX) * (Fintype.card W : ℝ) ≤ μX := by
        rw [show pX * (1 - pX) * (Fintype.card W : ℝ) = (1 - pX) * (pX * (Fintype.card W : ℝ)) by ring, hμX]
        nlinarith [show 0 < μX by positivity]
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      change pX * (1 - pX) * (Fintype.card W : ℝ) * μX ≤ 4 * (μX / 2) ^ 2
      nlinarith [show 0 < μX by positivity]
    have hbadY : ∑ SX : W → Bool, ∑ SY : W → Bool,
        (if μY / 2 ≤ |((Finset.univ.filter fun v => SY v = true).card : ℝ) - μY|
          then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) ≤
        4 * (2 : ℝ) ^ (-(α * (m : ℝ))) := by
      rw [Finset.sum_comm]
      have hfac : ∀ SY : W → Bool,
          ∑ SX : W → Bool, (if μY / 2 ≤ |((Finset.univ.filter fun v => SY v = true).card : ℝ) - μY|
            then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) =
          if μY / 2 ≤ |((Finset.univ.filter fun v => SY v = true).card : ℝ) - μY|
            then bernoulliWeight pY SY else 0 := by
        intro SY; split_ifs
        · rw [← Finset.sum_mul, bernoulli_sum_eq_one, one_mul]
        · simp
      simp_rw [hfac, ← Finset.sum_filter]
      have hch := weighted_chebyshev (Ω := W → Bool) (bernoulliWeight pY)
        (fun SY => ((Finset.univ.filter fun v => SY v = true).card : ℝ) - pY * (Fintype.card W : ℝ))
        (μY / 2) (bernoulliWeight_nonneg hpY0 hpY1) (by positivity)
      rw [bernoulli_sum_card_var, hμY] at hch
      refine hch.trans ?_
      have hle1 : pY * (1 - pY) * (Fintype.card W : ℝ) ≤ μY := by
        rw [show pY * (1 - pY) * (Fintype.card W : ℝ) = (1 - pY) * (pY * (Fintype.card W : ℝ)) by ring, hμY]
        nlinarith [show 0 < μY by positivity]
      rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      change pY * (1 - pY) * (Fintype.card W : ℝ) * μY ≤ 4 * (μY / 2) ^ 2
      nlinarith [show 0 < μY by positivity]
    have hbadE : ∑ SX : W → Bool, ∑ SY : W → Bool,
        (if μE / 2 ≤ |((Finset.univ.filter fun e : W × W =>
              SX e.1 = true ∧ SY e.2 = true ∧ wordAdj e.1 e.2).card : ℝ) - μE|
          then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) ≤
        4 * (2 : ℝ) ^ (-((α + β - 1) * (m : ℝ))) +
          4 * (2 : ℝ) ^ (-(β * (m : ℝ))) + 4 * (2 : ℝ) ^ (-(α * (m : ℝ))) := by
      have hch := weighted_chebyshev
        (fun P : (W → Bool) × (W → Bool) => bernoulliWeight pX P.1 * bernoulliWeight pY P.2)
        (fun P => ((Finset.univ.filter fun e : W × W =>
            P.1 e.1 = true ∧ P.2 e.2 = true ∧ wordAdj e.1 e.2).card : ℝ) - μE)
        (μE / 2)
        (fun P => mul_nonneg (bernoulliWeight_nonneg hpX0 hpX1 P.1)
          (bernoulliWeight_nonneg hpY0 hpY1 P.2))
        (by positivity)
      rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type] at hch
      have hvar := bernoulli_edge_var_le (wordAdj (k := k) (m := m)) (2 ^ (k * m)) (2 ^ (k * m))
        card_wordAdj_right card_wordAdj_left hpX0 hpX1 hpY0 hpY1
      dsimp only at hvar
      rw [show pX * pY * ((Finset.univ.filter fun e : W × W => wordAdj e.1 e.2).card : ℝ) = μE from hμE] at hvar
      have hD : ((2 ^ (k * m) : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) * (m : ℝ)) := by
        simp [← Real.rpow_natCast]
      have hED : pX * pY ^ 2 * ((Finset.univ.filter fun e : W × W => wordAdj e.1 e.2).card : ℝ) *
          ((2 ^ (k * m) : ℕ) : ℝ) = μE ^ 2 * (2 : ℝ) ^ (-(β * (m : ℝ))) := by
        rw [show (Finset.univ.filter fun e : W × W => wordAdj e.1 e.2) = E from rfl, hEcard, hD]
        simp only [pX, pY, μE, sq, K]
        repeat rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hED2 : pX ^ 2 * pY * ((Finset.univ.filter fun e : W × W => wordAdj e.1 e.2).card : ℝ) *
          ((2 ^ (k * m) : ℕ) : ℝ) = μE ^ 2 * (2 : ℝ) ^ (-(α * (m : ℝ))) := by
        rw [show (Finset.univ.filter fun e : W × W => wordAdj e.1 e.2).card = E.card from rfl, hEcard, hD]
        simp only [pX, pY, μE, sq, K]
        repeat rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      refine hch.trans ?_
      rw [hED, hED2] at hvar
      rw [div_le_iff₀ (by positivity)]
      have hμE_inv : (2 : ℝ) ^ (-((α + β - 1) * (m : ℝ))) * μE ^ 2 = μE := by
        simp only [μE, sq]
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      nlinarith
    have hpt : ∀ SX SY : W → Bool,
        (if ¬ HostOrderCheck α β SX SY then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) ≤
        (if μX / 2 ≤ |((Finset.univ.filter fun u => SX u = true).card : ℝ) - μX|
          then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) +
        (if μY / 2 ≤ |((Finset.univ.filter fun v => SY v = true).card : ℝ) - μY|
          then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) +
        (if μE / 2 ≤ |((Finset.univ.filter fun e : W × W =>
              SX e.1 = true ∧ SY e.2 = true ∧ wordAdj e.1 e.2).card : ℝ) - μE|
          then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) := by
      intro SX SY
      have hw : 0 ≤ bernoulliWeight pX SX * bernoulliWeight pY SY :=
        mul_nonneg (bernoulliWeight_nonneg hpX0 hpX1 SX) (bernoulliWeight_nonneg hpY0 hpY1 SY)
      by_cases hok : HostOrderCheck α β SX SY
      · simp only [hok, not_true_eq_false, ↓reduceIte]; positivity
      · simp only [hok, not_false_eq_true, ↓reduceIte]
        by_cases h1 : μX / 2 ≤ |((Finset.univ.filter fun u => SX u = true).card : ℝ) - μX|
        · simp only [h1, ↓reduceIte]; split_ifs <;> linarith
        by_cases h2 : μY / 2 ≤ |((Finset.univ.filter fun v => SY v = true).card : ℝ) - μY|
        · simp only [h1, h2, ↓reduceIte]; split_ifs <;> linarith
        by_cases h3 : μE / 2 ≤ |((Finset.univ.filter fun e : W × W =>
              SX e.1 = true ∧ SY e.2 = true ∧ wordAdj e.1 e.2).card : ℝ) - μE|
        · simp only [h1, h2, h3, ↓reduceIte]; linarith
        push Not at h1 h2 h3
        rw [abs_lt] at h1 h2 h3
        exfalso
        apply hok
        refine ⟨by linarith, by linarith [show 0 < μX by positivity],
          by linarith, by linarith [show 0 < μY by positivity], ?_⟩
        rw [thinnedProductGraph_edgeCount]
        linarith
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (W → Bool))) fun SX _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (W → Bool))) fun SY _ => hpt SX SY
    simp_rw [Finset.sum_add_distrib] at hsum_le
    linarith
  refine squeeze_zero (fun m => ?_) hbound ?_
  · refine Finset.sum_nonneg fun SX _ => Finset.sum_nonneg fun SY _ => ?_
    by_cases hok : HostOrderCheck α β SX SY
    · simp [hok]
    · simp only [hok, not_false_eq_true, ↓reduceIte]
      refine mul_nonneg (bernoulliWeight_nonneg (by positivity) ?_ SX)
        (bernoulliWeight_nonneg (by positivity) ?_ SY) <;>
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  · have ht1 := (two_rpow_neg_tendsto_zero hβ0).const_mul 8
    have ht2 := (two_rpow_neg_tendsto_zero hα0).const_mul 8
    have ht3 := (two_rpow_neg_tendsto_zero (show 0 < α + β - 1 by linarith)).const_mul 4
    simpa using (ht1.add ht2).add ht3

/-! ### Part 3: `StructureL_r`, binary entropy, and criterion (Section 3.3) -/

/-- A 3-layer graph `H ∈ ℒ_r` with parent parts `P_1, …, P_r` of size `l`, middle layer `V`
    of size `M`, and top layer `W` of size `Wsz` whose neighborhoods have size at most `r` and
    pairwise disjoint parent sets. -/
structure StructureL_r (r : ℕ) where
  l : ℕ
  M : ℕ
  Wsz : ℕ
  parentOf : Fin M → Fin r → Fin l
  wNbrs : Fin Wsz → Finset (Fin M)
  wNbrs_card : ∀ w : Fin Wsz, (wNbrs w).card ≤ r
  wNbrs_disj : ∀ w : Fin Wsz, ∀ v₁ ∈ wNbrs w, ∀ v₂ ∈ wNbrs w, v₁ ≠ v₂ →
    ∀ j : Fin r, parentOf v₁ j ≠ parentOf v₂ j

/-- View a `StructureL_r r` as a `LayeredGraph 2`. -/
def StructureL_r.toLayeredGraph {r : ℕ} (H : StructureL_r r) : LayeredGraph 2 where
  sz
    | ⟨0, _⟩ => r * H.l
    | ⟨1, _⟩ => H.M
    | ⟨2, _⟩ => H.Wsz
  parents
    | ⟨0, _⟩ => fun v => Finset.univ.image fun j : Fin r => finProdFinEquiv (j, H.parentOf v j)
    | ⟨1, _⟩ => fun w => H.wNbrs w

/-- Parent-layer vertex `(j, x) ∈ P_j` of `H`. -/
def StructureL_r.pVert {r : ℕ} (H : StructureL_r r) (j : Fin r) (x : Fin H.l) :
    H.toLayeredGraph.Vert :=
  ⟨0, finProdFinEquiv (j, x)⟩

/-- Middle-layer vertex `v ∈ V` of `H`. -/
def StructureL_r.vVert {r : ℕ} (H : StructureL_r r) (v : Fin H.M) :
    H.toLayeredGraph.Vert :=
  ⟨1, v⟩

/-- Top-layer vertex `w ∈ W` of `H`. -/
def StructureL_r.wVert {r : ℕ} (H : StructureL_r r) (w : Fin H.Wsz) :
    H.toLayeredGraph.Vert :=
  ⟨2, w⟩

lemma StructureL_r.adj_pVert_vVert {r : ℕ} (H : StructureL_r r)
    (j : Fin r) (x : Fin H.l) (v : Fin H.M) :
    H.toLayeredGraph.toSimpleGraph.Adj (H.pVert j x) (H.vVert v) ↔ H.parentOf v j = x := by
  change H.toLayeredGraph.Adj ⟨0, finProdFinEquiv (j, x)⟩ ⟨1, v⟩ ↔ _
  simp only [LayeredGraph.Adj]
  constructor
  · rintro (⟨k, hi, hj, hmem⟩ | ⟨k, hi, _, _⟩)
    · have hk0 : k = 0 := Fin.ext (by have := congrArg Fin.val hi; simpa using this.symm)
      subst hk0
      change finProdFinEquiv (j, x) ∈
        Finset.univ.image (fun j' : Fin r => finProdFinEquiv (j', H.parentOf v j')) at hmem
      rcases Finset.mem_image.mp hmem with ⟨j', _, hj'⟩
      have heq := Prod.mk.inj (finProdFinEquiv.injective hj')
      rw [← heq.1]; exact heq.2
    · have := congrArg Fin.val hi; simp at this
  · intro h
    refine Or.inl ⟨0, rfl, rfl, ?_⟩
    change finProdFinEquiv (j, x) ∈
      Finset.univ.image (fun j' : Fin r => finProdFinEquiv (j', H.parentOf v j'))
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [h]⟩

lemma StructureL_r.adj_vVert_wVert {r : ℕ} (H : StructureL_r r)
    (v : Fin H.M) (w : Fin H.Wsz) :
    H.toLayeredGraph.toSimpleGraph.Adj (H.vVert v) (H.wVert w) ↔ v ∈ H.wNbrs w := by
  change H.toLayeredGraph.Adj ⟨1, v⟩ ⟨2, w⟩ ↔ _
  simp only [LayeredGraph.Adj]
  constructor
  · rintro (⟨k, hi, hj, hmem⟩ | ⟨k, _, hj, _⟩)
    · have hk1 : k = 1 := Fin.ext (by have := congrArg Fin.val hi; simpa using this.symm)
      subst hk1
      exact hmem
    · have := congrArg Fin.val hj; simp at this; omega
  · intro h
    exact Or.inl ⟨1, rfl, rfl, h⟩

/-- Property 1 (Section 3.3): selector-cost average on parent tuples of `V` matches the full
    product `P_1 × ⋯ × P_r` up to `+ δ / 16`. -/
noncomputable def StructureL_r.Prop1 {r : ℕ} (H : StructureL_r r) (k : ℕ) (δ : ℝ) : Prop :=
  ∀ (a : Fin r → Fin H.l → Alpha k) (f : Selector k),
    (∑ v : Fin H.M, selectorPhi f (fun j => a j (H.parentOf v j))) / (H.M : ℝ) ≤
      (∑ t : Fin r → Fin H.l, selectorPhi f (fun j => a j (t j))) / ((H.l : ℝ) ^ r) + δ / 16

/-- Property 2 (Section 3.3): any conflict-free symbol assignment on `V` agrees with some selector
    on all but at most `τ * M` positions. -/
def StructureL_r.Prop2 {r : ℕ} (H : StructureL_r r) (k : ℕ) (τ : ℝ) : Prop :=
  ∀ (b : Fin H.M → Alpha k),
    (∀ w : Fin H.Wsz, ∀ v₁ ∈ H.wNbrs w, ∀ v₂ ∈ H.wNbrs w,
      ∃ z : Alpha k, alphaAdj z (b v₁) ∧ alphaAdj z (b v₂)) →
    ∃ f : Selector k,
      ((Finset.univ.filter fun v : Fin H.M => (b v).2 ≠ f (b v).1).card : ℝ) ≤ τ * (H.M : ℝ)

/-- An oriented copy of `H : StructureL_r r` in a bipartite graph `G` places `P, W` (even layers)
    in `V₁` and `V` (odd layer) in `V₂`. -/
def IsOrientedL_rCopy {r : ℕ} {V₁ V₂ : Type*} (H : StructureL_r r) (G : BipGraph V₁ V₂)
    (φ : H.toLayeredGraph.toSimpleGraph.Copy G.toSimpleGraph) : Prop :=
  ∀ u : H.toLayeredGraph.Vert,
    if u.1.val % 2 = 0 then (∃ a, φ u = Sum.inl a) else (∃ b, φ u = Sum.inr b)

/-- Binary entropy `h(u) = -u log_2 u - (1 - u) log_2 (1 - u)`. -/
noncomputable def binEnt (u : ℝ) : ℝ :=
  -u * Real.logb 2 u - (1 - u) * Real.logb 2 (1 - u)

private lemma exists_tau_binEnt_le (K ε : ℝ) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 / 2 ∧ binEnt τ + K * τ ≤ ε := by
  have _ := hK
  have hcont : Continuous (fun u : ℝ => binEnt u + K * u) := by
    have h1 : Continuous binEnt := by
      have heq : binEnt = fun u => (Real.negMulLog u + Real.negMulLog (1 - u)) / Real.log 2 := by
        funext u; simp only [binEnt, Real.negMulLog, Real.logb]; ring
      rw [heq]
      exact (Real.continuous_negMulLog.add
        (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _
    exact h1.add (continuous_const.mul continuous_id)
  have h0 : binEnt 0 + K * 0 = 0 := by simp [binEnt]
  have ht := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  rcases ht with ⟨δ, hδ, hmap⟩
  refine ⟨min (1 / 4) (δ / 2), lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  have hdist : dist (min (1 / 4) (δ / 2)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by norm_num) (by linarith))]
    linarith [min_le_right (1 / 4) (δ / 2)]
  have := hmap hdist
  rw [Real.dist_eq, h0, sub_zero] at this
  exact (abs_lt.mp this).2.le

private lemma card_subsets_le_binEnt {M : ℕ} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) :
    ((Finset.univ.filter fun I : Finset (Fin M) => (I.card : ℝ) ≤ τ * (M : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ (binEnt τ * (M : ℝ)) := by
  have h1mτ : 0 < 1 - τ := by linarith
  have hsum1 : ∑ I : Finset (Fin M), τ ^ I.card * (1 - τ) ^ (M - I.card) = 1 := by
    conv_rhs => rw [← bernoulli_sum_eq_one (α := Fin M) τ]
    refine Finset.sum_bij (fun (I : Finset (Fin M)) _ => fun i : Fin M => decide (i ∈ I))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro I₁ _ I₂ _ h
      ext i
      have := congrFun h i
      simpa using this
    · intro S _
      refine ⟨Finset.univ.filter (fun i => S i = true), Finset.mem_univ _, ?_⟩
      funext i; simp
    · intro I _
      unfold bernoulliWeight
      simp only [decide_eq_true_eq, Finset.prod_ite, Finset.prod_const,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hcomp : (Finset.univ.filter fun i : Fin M => i ∉ I) = Finset.univ \ I := by
        ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  have hlow : ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin M) => (I.card : ℝ) ≤ τ * (M : ℝ)),
      (2 : ℝ) ^ (-(binEnt τ * (M : ℝ))) ≤ τ ^ I.card * (1 - τ) ^ (M - I.card) := by
    intro I hI
    have hIc : (I.card : ℝ) ≤ τ * (M : ℝ) := (Finset.mem_filter.mp hI).2
    have hI_le_M : I.card ≤ M := (Finset.card_le_univ I).trans_eq (Fintype.card_fin M)
    have hratio : τ / (1 - τ) ≤ 1 := (div_le_one h1mτ).mpr (by linarith)
    have hratio_pos : 0 < τ / (1 - τ) := div_pos hτ0 h1mτ
    have hlhs_eq : (2 : ℝ) ^ (-(binEnt τ * (M : ℝ))) =
        (1 - τ) ^ M * (τ / (1 - τ)) ^ (τ * (M : ℝ)) := by
      have hτ_eq : (2 : ℝ) ^ (τ * Real.logb 2 τ * (M : ℝ)) = τ ^ (τ * (M : ℝ)) := by
        rw [show τ * Real.logb 2 τ * (M : ℝ) = Real.logb 2 τ * (τ * (M : ℝ)) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hτ0]
      have h1m_eq : (2 : ℝ) ^ ((1 - τ) * Real.logb 2 (1 - τ) * (M : ℝ)) =
          (1 - τ) ^ ((1 - τ) * (M : ℝ)) := by
        rw [show (1 - τ) * Real.logb 2 (1 - τ) * (M : ℝ) =
            Real.logb 2 (1 - τ) * ((1 - τ) * (M : ℝ)) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) h1mτ]
      rw [show -(binEnt τ * (M : ℝ)) =
          τ * Real.logb 2 τ * (M : ℝ) + (1 - τ) * Real.logb 2 (1 - τ) * (M : ℝ) by
            simp only [binEnt]; ring,
        Real.rpow_add (by norm_num), hτ_eq, h1m_eq,
        Real.div_rpow hτ0.le h1mτ.le, ← Real.rpow_natCast (1 - τ) M]
      rw [show (1 - τ) ^ (M : ℝ) * (τ ^ (τ * (M : ℝ)) / (1 - τ) ^ (τ * (M : ℝ))) =
          τ ^ (τ * (M : ℝ)) * ((1 - τ) ^ (M : ℝ) / (1 - τ) ^ (τ * (M : ℝ))) by ring,
        ← Real.rpow_sub h1mτ]
      congr 2; ring
    have hrhs_eq : τ ^ I.card * (1 - τ) ^ (M - I.card) =
        (1 - τ) ^ M * (τ / (1 - τ)) ^ I.card := by
      rw [div_pow, ← mul_div_assoc, mul_comm ((1 - τ) ^ M) (τ ^ I.card), mul_div_assoc,
        pow_sub₀ (1 - τ) h1mτ.ne' hI_le_M, div_eq_mul_inv]
    rw [hlhs_eq, hrhs_eq, ← Real.rpow_natCast (τ / (1 - τ)) I.card]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hratio_pos hratio hIc) (pow_nonneg h1mτ.le M)
  have hle1 : ((Finset.univ.filter fun I : Finset (Fin M) => (I.card : ℝ) ≤ τ * (M : ℝ)).card : ℝ) *
      (2 : ℝ) ^ (-(binEnt τ * (M : ℝ))) ≤ 1 := by
    calc _ = ∑ _I ∈ Finset.univ.filter (fun I : Finset (Fin M) => (I.card : ℝ) ≤ τ * (M : ℝ)),
              (2 : ℝ) ^ (-(binEnt τ * (M : ℝ))) := by simp
      _ ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin M) => (I.card : ℝ) ≤ τ * (M : ℝ)),
              τ ^ I.card * (1 - τ) ^ (M - I.card) := Finset.sum_le_sum hlow
      _ ≤ ∑ I : Finset (Fin M), τ ^ I.card * (1 - τ) ^ (M - I.card) :=
          Finset.sum_le_univ_sum_of_nonneg fun I => mul_nonneg (pow_nonneg hτ0.le _) (pow_nonneg h1mτ.le _)
      _ = 1 := hsum1
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_one (by positivity)] at hle1
  exact hle1

private lemma prod_empDist_avg {α : Type*} [Fintype α] [DecidableEq α] {r l : ℕ} (_hl : 1 ≤ l)
    (a : Fin r → Fin l → α) (g : (Fin r → α) → ℝ) :
    ∑ T : Fin r → α, (∏ j : Fin r, empDist (a j) (T j)) * g T =
      (∑ t : Fin r → Fin l, g (fun j => a j (t j))) / ((l : ℝ) ^ r) := by
  have hprod : ∀ T : Fin r → α, ∏ j : Fin r, empDist (a j) (T j) =
      ((Finset.univ.filter fun t : Fin r → Fin l => (fun j => a j (t j)) = T).card : ℝ) /
        ((l : ℝ) ^ r) := by
    intro T
    simp only [empDist, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
    congr 1
    rw [← Nat.cast_prod, ← card_pi_subset_bound]
    congr 2
    ext t
    simp [funext_iff]
  simp_rw [hprod, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  symm
  calc ∑ t : Fin r → Fin l, g (fun j => a j (t j))
      = ∑ t : Fin r → Fin l, ∑ T : Fin r → α, if (fun j => a j (t j)) = T then g T else 0 := by
        refine Finset.sum_congr rfl fun t _ => by simp
    _ = ∑ T : Fin r → α, ∑ t : Fin r → Fin l, if (fun j => a j (t j)) = T then g T else 0 :=
        Finset.sum_comm
    _ = ∑ T : Fin r → α,
          ((Finset.univ.filter fun t : Fin r → Fin l => (fun j => a j (t j)) = T).card : ℝ) * g T := by
        refine Finset.sum_congr rfl fun T _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma criterion_count_V {r k m : ℕ} (hr : 1 ≤ r) (δ τ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hk_alpha : ∀ (μ : Fin r → Alpha k → ℝ),
      (∀ j : Fin r, IsRegularDist (δ / (32 * ((r : ℝ) + 1) ^ 2)) (μ j)) →
      ∀ f : Selector k,
        ∑ T : Fin r → Alpha k, (∏ j : Fin r, μ j (T j)) * selectorPhi f T ≤
          (k + 1 : ℝ) - ((r : ℝ) + 1) + δ / 16 +
            (r : ℝ) * ((r : ℝ) + 1) * (δ / (32 * ((r : ℝ) + 1) ^ 2)))
    (H : StructureL_r r) (hl : 1 ≤ H.l) (hM : 1 ≤ H.M) (hp1 : H.Prop1 k δ)
    (ψP : Fin r → Fin H.l → Fin m → Alpha k)
    (hψP_reg : ∀ j : Fin r, IsEmpRegularList (δ / (32 * ((r : ℝ) + 1) ^ 2)) (ψP j))
    (fs : Fin m → Selector k) (Es : Fin m → Finset (Fin H.M))
    (hEs_le : ∀ c : Fin m, ((Es c).card : ℝ) ≤ τ * (H.M : ℝ)) :
    ((Finset.univ.filter fun ψV : Fin H.M → Fin m → Alpha k =>
      Function.Injective ψV ∧ ∀ c : Fin m, ∀ v : Fin H.M, v ∉ Es c →
        (ψV v c).2 = fs c (ψV v c).1 ∧
          ∀ j : Fin r, alphaAdj (ψP j (H.parentOf v j) c) ((ψV v c).1, fs c (ψV v c).1)).card : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) * (H.M : ℝ) * ((k + 1 : ℝ) * τ + ((k + 1 : ℝ) - ((r : ℝ) + 1) + δ / 4))) := by
  set K : ℝ := (k + 1 : ℝ)
  set s : ℝ := (r : ℝ) + 1
  set η : ℝ := δ / (32 * s ^ 2)
  have hs2 : 2 ≤ s := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hMpos : (0 : ℝ) < (H.M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_bound : (r : ℝ) * s * η ≤ δ / 32 := by
    simp only [η]
    have hs_pos : 0 < s := by linarith
    rw [show (r : ℝ) * s * (δ / (32 * s ^ 2)) = (r : ℝ) * δ / (32 * s) by field_simp]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (r : ℝ) ≤ s by linarith]
  let Allow : Fin m × Fin H.M → Finset (Alpha k) := fun cv =>
    if cv.2 ∈ Es cv.1 then Finset.univ
    else (Finset.univ.filter fun y : Fin k → Bool =>
      ∀ j : Fin r, alphaAdj (ψP j (H.parentOf cv.2 j) cv.1) (y, fs cv.1 y)).image
        fun y => (y, fs cv.1 y)
  have hV_le : (Finset.univ.filter fun ψV : Fin H.M → Fin m → Alpha k =>
      Function.Injective ψV ∧ ∀ c : Fin m, ∀ v : Fin H.M, v ∉ Es c →
        (ψV v c).2 = fs c (ψV v c).1 ∧
          ∀ j : Fin r, alphaAdj (ψP j (H.parentOf v j) c) ((ψV v c).1, fs c (ψV v c).1)).card ≤
      ∏ cv : Fin m × Fin H.M, (Allow cv).card := by
    rw [← card_pi_subset_bound Allow]
    refine Finset.card_le_card_of_injOn (fun ψV cv => ψV cv.2 cv.1) ?_ ?_
    · intro ψV hψV
      have hc := (Finset.mem_filter.mp hψV).2.2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun ⟨c, v⟩ => ?_⟩
      simp only [Allow]
      split_ifs with hv
      · exact Finset.mem_univ _
      · rcases hc c v hv with ⟨hbit, hadj⟩
        refine Finset.mem_image.mpr ⟨(ψV v c).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
        rw [← hbit]
    · intro ψ₁ _ ψ₂ _ heq
      funext v c; exact congrFun heq (c, v)
  have hAllow_le : ∀ c : Fin m, ∀ v : Fin H.M,
      ((Allow (c, v)).card : ℝ) ≤
        (if v ∈ Es c then (2 : ℝ) ^ K else 1) *
          (2 : ℝ) ^ selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c) := by
    intro c v
    simp only [Allow]
    split_ifs with hv
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c) :=
        Real.one_le_rpow (by norm_num) (selectorPhi_nonneg _ _)
      have hA : ((Finset.univ : Finset (Alpha k)).card : ℝ) = (2 : ℝ) ^ K := by
        rw [Finset.card_univ, card_alpha, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
        simp [K]
      rw [hA]
      exact le_mul_of_one_le_right (by positivity) h1
    · rw [one_mul]
      have himg := Finset.card_image_le
        (s := Finset.univ.filter fun y : Fin k → Bool =>
          ∀ j : Fin r, alphaAdj (ψP j (H.parentOf v j) c) (y, fs c y))
        (f := fun y => (y, fs c y))
      calc _ ≤ ((Finset.univ.filter fun y : Fin k → Bool =>
              ∀ j : Fin r, alphaAdj (ψP j (H.parentOf v j) c) (y, fs c y)).card : ℝ) :=
            Nat.cast_le.mpr himg
        _ ≤ max (1 : ℝ) _ := le_max_right _ _
        _ = (2 : ℝ) ^ selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c) := by
            unfold selectorPhi
            rw [Real.rpow_logb (by norm_num) (by norm_num)
              (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  have hphi_sum : ∑ c : Fin m, ∑ v : Fin H.M,
      selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c) ≤
      (m : ℝ) * (H.M : ℝ) * (K - s + δ / 4) := by
    let GoodC := Finset.univ.filter fun c : Fin m =>
      ∀ j : Fin r, IsRegularDist η (empDist fun x : Fin H.l => ψP j x c)
    have hbadC : ((Finset.univ.filter fun c : Fin m => c ∉ GoodC).card : ℝ) ≤
        (r : ℝ) * η * (m : ℝ) := by
      have hsub : Finset.univ.filter (fun c : Fin m => c ∉ GoodC) ⊆
          Finset.univ.biUnion fun j : Fin r =>
            Finset.univ.filter fun c : Fin m =>
              ¬ IsRegularDist η (empDist fun x : Fin H.l => ψP j x c) := by
        intro c hc
        have hnot := (Finset.mem_filter.mp hc).2
        simp only [GoodC, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
        rcases hnot with ⟨j, hj⟩
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      calc _ ≤ ∑ j : Fin r, ((Finset.univ.filter fun c : Fin m =>
              ¬ IsRegularDist η (empDist fun x : Fin H.l => ψP j x c)).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin r, η * (m : ℝ) := Finset.sum_le_sum fun j _ => hψP_reg j
        _ = (r : ℝ) * η * (m : ℝ) := by simp; ring
    have hgood_col : ∀ c ∈ GoodC,
        ∑ v : Fin H.M, selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c) ≤
          (H.M : ℝ) * (K - s + δ / 8 + (r : ℝ) * s * η) := by
      intro c hc
      have h1 := hp1 (fun j x => ψP j x c) (fs c)
      have h2 := hk_alpha (fun j => empDist fun x : Fin H.l => ψP j x c)
        (Finset.mem_filter.mp hc).2 (fs c)
      rw [prod_empDist_avg hl] at h2
      rw [div_le_iff₀ hMpos] at h1
      have : (∑ t : Fin r → Fin H.l, selectorPhi (fs c) (fun j => ψP j (t j) c)) /
          (H.l : ℝ) ^ r + δ / 16 ≤ K - s + δ / 8 + (r : ℝ) * s * η := by linarith
      nlinarith
    have hbad_col : ∀ c : Fin m,
        ∑ v : Fin H.M, selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c) ≤
          (H.M : ℝ) * K := by
      intro c
      calc _ ≤ ∑ _v : Fin H.M, K := Finset.sum_le_sum fun v _ => by
            linarith [selectorPhi_le_k (fs c) (fun j => ψP j (H.parentOf v j) c)]
        _ = (H.M : ℝ) * K := by simp
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m => c ∈ GoodC)]
    set A := K - s + δ / 8 + (r : ℝ) * s * η
    have hcsum : ((Finset.univ.filter fun c : Fin m => c ∈ GoodC).card : ℝ) +
        ((Finset.univ.filter fun c : Fin m => c ∉ GoodC).card : ℝ) = (m : ℝ) := by
      have hnat := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun c : Fin m => c ∈ GoodC)
      simp only [Finset.card_univ, Fintype.card_fin] at hnat
      exact_mod_cast hnat
    have hKA_nn : 0 ≤ K - A := by simp only [A]; linarith
    have hKA_le : K - A ≤ s := by
      have hη_nn : 0 ≤ (r : ℝ) * s * η := by positivity
      simp only [A]; linarith
    have hbc_mul : ((Finset.univ.filter fun c : Fin m => c ∉ GoodC).card : ℝ) * (K - A) ≤
        (r : ℝ) * η * (m : ℝ) * s := by
      calc _ ≤ ((Finset.univ.filter fun c : Fin m => c ∉ GoodC).card : ℝ) * s :=
            mul_le_mul_of_nonneg_left hKA_le (Nat.cast_nonneg _)
        _ ≤ (r : ℝ) * η * (m : ℝ) * s := mul_le_mul_of_nonneg_right hbadC (by linarith)
    have s1 : ∑ c ∈ Finset.univ.filter (fun c => c ∈ GoodC),
        ∑ v : Fin H.M, selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c) ≤
        ((Finset.univ.filter fun c : Fin m => c ∈ GoodC).card : ℝ) * ((H.M : ℝ) * A) := by
      calc _ ≤ ∑ _c ∈ Finset.univ.filter (fun c => c ∈ GoodC), (H.M : ℝ) * A :=
            Finset.sum_le_sum fun c hc => hgood_col c (Finset.mem_filter.mp hc).2
        _ = _ := by simp
    have s2 : ∑ c ∈ Finset.univ.filter (fun c => c ∉ GoodC),
        ∑ v : Fin H.M, selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c) ≤
        ((Finset.univ.filter fun c : Fin m => c ∉ GoodC).card : ℝ) * ((H.M : ℝ) * K) := by
      calc _ ≤ ∑ _c ∈ Finset.univ.filter (fun c => c ∉ GoodC), (H.M : ℝ) * K :=
            Finset.sum_le_sum fun c _ => hbad_col c
        _ = _ := by simp
    have hcombine1 : ((Finset.univ.filter fun c : Fin m => c ∈ GoodC).card : ℝ) * ((H.M : ℝ) * A) +
        ((Finset.univ.filter fun c : Fin m => c ∉ GoodC).card : ℝ) * ((H.M : ℝ) * K) =
        (H.M : ℝ) * ((m : ℝ) * A +
          ((Finset.univ.filter fun c : Fin m => c ∉ GoodC).card : ℝ) * (K - A)) := by
      linear_combination (H.M : ℝ) * A * hcsum
    have hstep2 : (m : ℝ) * A + (r : ℝ) * η * (m : ℝ) * s ≤ (m : ℝ) * (K - s + δ / 4) := by
      have hmn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      simp only [A]; nlinarith
    nlinarith
  have hE_sum : ∑ c : Fin m, ∑ v : Fin H.M, (if v ∈ Es c then K else 0) ≤
      (m : ℝ) * (H.M : ℝ) * (K * τ) := by
    calc ∑ c : Fin m, ∑ v : Fin H.M, (if v ∈ Es c then K else 0)
        = ∑ c : Fin m, ((Es c).card : ℝ) * K := by
          refine Finset.sum_congr rfl fun c _ => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _c : Fin m, (τ * (H.M : ℝ)) * K :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hEs_le c) (by positivity)
      _ = (m : ℝ) * (H.M : ℝ) * (K * τ) := by simp; ring
  calc _ ≤ ∏ c : Fin m, ∏ v : Fin H.M, ((Allow (c, v)).card : ℝ) := by
        rw [← Fintype.prod_prod_type', ← Nat.cast_prod]
        exact Nat.cast_le.mpr hV_le
    _ ≤ ∏ c : Fin m, ∏ v : Fin H.M,
          ((2 : ℝ) ^ (if v ∈ Es c then K else 0) *
            (2 : ℝ) ^ selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c)) := by
        refine prod_le_prod_nonneg Finset.univ
          (fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          fun c _ => prod_le_prod_nonneg Finset.univ (fun _ _ => Nat.cast_nonneg _) fun v _ => ?_
        have h := hAllow_le c v
        rwa [show (if v ∈ Es c then (2 : ℝ) ^ K else 1) = (2 : ℝ) ^ (if v ∈ Es c then K else 0) by
          split_ifs <;> simp] at h
    _ = (2 : ℝ) ^ (∑ c : Fin m, ∑ v : Fin H.M, (if v ∈ Es c then K else 0)) *
          (2 : ℝ) ^ (∑ c : Fin m, ∑ v : Fin H.M,
            selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c)) := by
        simp_rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ = (2 : ℝ) ^ ((∑ c : Fin m, ∑ v : Fin H.M, (if v ∈ Es c then K else 0)) +
          ∑ c : Fin m, ∑ v : Fin H.M,
            selectorPhi (fs c) (fun j => ψP j (H.parentOf v j) c)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * (H.M : ℝ) * (K * τ + (K - s + δ / 4))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Core engine for Lemma 6 (Section 3.3): given the alphabet and regularity guarantees on `k, H`,
    the joint Bernoulli weight of `(SX, SY)` having an oriented copy of `H` tends to `0`. -/
theorem lemma_criterion_of (r k : ℕ) (hr : 1 ≤ r) (δ β τ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hβ0 : 0 < β) (hβK : β < (k + 1 : ℝ)) (hαK : ((r : ℝ) + 1) - δ < (k + 1 : ℝ))
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hτ : binEnt τ + (k + 1 : ℝ) * τ ≤ δ / 16)
    (hk_alpha : ∀ (μ : Fin r → Alpha k → ℝ),
      (∀ j : Fin r, IsRegularDist (δ / (32 * ((r : ℝ) + 1) ^ 2)) (μ j)) →
      ∀ f : Selector k,
        ∑ T : Fin r → Alpha k, (∏ j : Fin r, μ j (T j)) * selectorPhi f T ≤
          (k + 1 : ℝ) - ((r : ℝ) + 1) + δ / 16 +
            (r : ℝ) * ((r : ℝ) + 1) * (δ / (32 * ((r : ℝ) + 1) ^ 2)))
    (H : StructureL_r r) (hl : 1 ≤ H.l) (hM : 1 ≤ H.M)
    (hreg : Filter.Tendsto (regularFailProb k β (δ / (32 * ((r : ℝ) + 1) ^ 2)) H.l)
      Filter.atTop (nhds 0))
    (hL7 : β * (r : ℝ) * (H.l : ℝ) + (2 : ℝ) ^ k ≤ δ * (H.M : ℝ) / 8)
    (hp1 : H.Prop1 k δ) (hp2 : H.Prop2 k τ) :
    Filter.Tendsto (fun m : ℕ =>
      open Classical in
      ∑ SX : (Fin m → Alpha k) → Bool, ∑ SY : (Fin m → Alpha k) → Bool,
        if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
            IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ then
          bernoulliWeight ((2 : ℝ) ^ ((β - (k + 1 : ℝ)) * (m : ℝ))) SX *
            bernoulliWeight ((2 : ℝ) ^ ((((r : ℝ) + 1) - δ - (k + 1 : ℝ)) * (m : ℝ))) SY
        else 0) Filter.atTop (nhds 0) := by
  have _ := hβ0
  set K : ℝ := (k + 1 : ℝ)
  set s : ℝ := (r : ℝ) + 1
  set η : ℝ := δ / (32 * s ^ 2)
  set α : ℝ := s - δ
  have hs2 : 2 ≤ s := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hMpos : (0 : ℝ) < (H.M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ (H.M : ℝ) := by exact_mod_cast hM
  have hbound : ∀ m : ℕ,
      (open Classical in
        ∑ SX : (Fin m → Alpha k) → Bool, ∑ SY : (Fin m → Alpha k) → Bool,
          if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
              IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ then
            bernoulliWeight ((2 : ℝ) ^ ((β - K) * (m : ℝ))) SX *
              bernoulliWeight ((2 : ℝ) ^ ((α - K) * (m : ℝ))) SY
          else 0) ≤
      regularFailProb k β η H.l m + (2 : ℝ) ^ (-((9 * δ / 16) * (m : ℝ))) := by
    intro m
    set pX : ℝ := (2 : ℝ) ^ ((β - K) * (m : ℝ))
    set pY : ℝ := (2 : ℝ) ^ ((α - K) * (m : ℝ))
    have hpX0 : 0 ≤ pX := by positivity
    have hpY0 : 0 ≤ pY := by positivity
    have hpX1 : pX ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    have hpY1 : pY ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    set W := Fin m → Alpha k
    let RegBad : (W → Bool) → Prop := fun SX =>
      ∃ L : Fin H.l → W, Function.Injective L ∧ (∀ i, SX (L i) = true) ∧ ¬ IsEmpRegularList η L
    let GoodP : (Fin r → Fin H.l → W) → Prop := fun ψP =>
      Function.Injective (Function.uncurry ψP) ∧ ∀ j : Fin r, IsEmpRegularList η (ψP j)
    let GoodE : (Fin m → Finset (Fin H.M)) → Prop := fun Es =>
      ∀ c : Fin m, ((Es c).card : ℝ) ≤ τ * (H.M : ℝ)
    let CompatV : (Fin r → Fin H.l → W) → (Fin m → Selector k) → (Fin m → Finset (Fin H.M)) →
        (Fin H.M → W) → Prop := fun ψP fs Es ψV =>
      Function.Injective ψV ∧
      ∀ c : Fin m, ∀ v : Fin H.M, v ∉ Es c →
        (ψV v c).2 = fs c (ψV v c).1 ∧
          ∀ j : Fin r, alphaAdj (ψP j (H.parentOf v j) c) ((ψV v c).1, fs c (ψV v c).1)
    let Case2 : (W → Bool) × (W → Bool) → Prop := fun S =>
      ∃ (ψP : Fin r → Fin H.l → W) (fs : Fin m → Selector k) (Es : Fin m → Finset (Fin H.M))
        (ψV : Fin H.M → W),
        GoodP ψP ∧ GoodE Es ∧ CompatV ψP fs Es ψV ∧
        (∀ j x, S.1 (ψP j x) = true) ∧ (∀ v, S.2 (ψV v) = true)
    have hcopy_split : ∀ SX SY : W → Bool,
        (∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
          IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ) →
        RegBad SX ∨ Case2 (SX, SY) := by
      rintro SX SY ⟨φ, hori⟩
      have hp_ex : ∀ j x, ∃ a : { u : W // SX u = true }, φ (H.pVert j x) = Sum.inl a := by
        intro j x; simpa [IsOrientedL_rCopy, StructureL_r.pVert] using hori (H.pVert j x)
      have hv_ex : ∀ v, ∃ b : { v : W // SY v = true }, φ (H.vVert v) = Sum.inr b := by
        intro v; simpa [IsOrientedL_rCopy, StructureL_r.vVert] using hori (H.vVert v)
      have hw_ex : ∀ w, ∃ a : { u : W // SX u = true }, φ (H.wVert w) = Sum.inl a := by
        intro w; simpa [IsOrientedL_rCopy, StructureL_r.wVert] using hori (H.wVert w)
      let ψP : Fin r → Fin H.l → W := fun j x => (Classical.choose (hp_ex j x)).1
      let ψV : Fin H.M → W := fun v => (Classical.choose (hv_ex v)).1
      let ψW : Fin H.Wsz → W := fun w => (Classical.choose (hw_ex w)).1
      have hψP_mem : ∀ j x, SX (ψP j x) = true := fun j x => (Classical.choose (hp_ex j x)).2
      have hψV_mem : ∀ v, SY (ψV v) = true := fun v => (Classical.choose (hv_ex v)).2
      have hψP_inj : Function.Injective (Function.uncurry ψP) := by
        rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ heq
        have h1 : Classical.choose (hp_ex j₁ x₁) = Classical.choose (hp_ex j₂ x₂) := Subtype.ext heq
        have h2 : φ (H.pVert j₁ x₁) = φ (H.pVert j₂ x₂) := by
          rw [Classical.choose_spec (hp_ex j₁ x₁), Classical.choose_spec (hp_ex j₂ x₂), h1]
        have h3 := φ.injective h2
        have h4 : finProdFinEquiv (j₁, x₁) = finProdFinEquiv (j₂, x₂) := by
          exact eq_of_heq (Sigma.mk.inj h3).2
        exact finProdFinEquiv.injective h4
      have hψV_inj : Function.Injective ψV := by
        intro v₁ v₂ heq
        have h1 : φ (H.vVert v₁) = φ (H.vVert v₂) := by
          rw [Classical.choose_spec (hv_ex v₁), Classical.choose_spec (hv_ex v₂), Subtype.ext heq]
        exact eq_of_heq (Sigma.mk.inj (φ.injective h1)).2
      by_cases hall : ∀ j : Fin r, IsEmpRegularList η (ψP j)
      · right
        have hsel : ∀ c : Fin m, ∃ f : Selector k,
            ((Finset.univ.filter fun v : Fin H.M => (ψV v c).2 ≠ f (ψV v c).1).card : ℝ) ≤
              τ * (H.M : ℝ) := by
          intro c
          refine hp2 (fun v => ψV v c) ?_
          intro w v₁ hv₁ v₂ hv₂
          refine ⟨ψW w c, ?_, ?_⟩
          · have hadj := φ.toHom.map_rel' ((H.adj_vVert_wVert v₁ w).mpr hv₁)
            change (thinnedProductGraph SX SY).toSimpleGraph.Adj (φ _) (φ _) at hadj
            rw [Classical.choose_spec (hv_ex v₁), Classical.choose_spec (hw_ex w)] at hadj
            exact hadj c
          · have hadj := φ.toHom.map_rel' ((H.adj_vVert_wVert v₂ w).mpr hv₂)
            change (thinnedProductGraph SX SY).toSimpleGraph.Adj (φ _) (φ _) at hadj
            rw [Classical.choose_spec (hv_ex v₂), Classical.choose_spec (hw_ex w)] at hadj
            exact hadj c
        let fs : Fin m → Selector k := fun c => Classical.choose (hsel c)
        let Es : Fin m → Finset (Fin H.M) := fun c =>
          Finset.univ.filter fun v : Fin H.M => (ψV v c).2 ≠ fs c (ψV v c).1
        refine ⟨ψP, fs, Es, ψV, ⟨hψP_inj, hall⟩, fun c => Classical.choose_spec (hsel c),
          ⟨hψV_inj, fun c v hv => ?_⟩, hψP_mem, hψV_mem⟩
        have hbit : (ψV v c).2 = fs c (ψV v c).1 := by
          simp only [Es, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
          exact hv
        refine ⟨hbit, fun j => ?_⟩
        have hadj := φ.toHom.map_rel' ((H.adj_pVert_vVert j (H.parentOf v j) v).mpr rfl)
        change (thinnedProductGraph SX SY).toSimpleGraph.Adj (φ _) (φ _) at hadj
        rw [Classical.choose_spec (hp_ex j (H.parentOf v j)), Classical.choose_spec (hv_ex v)] at hadj
        have hc := hadj c
        change alphaAdj (ψP j (H.parentOf v j) c) (ψV v c) at hc
        rwa [← hbit, Prod.mk.eta]
      · left
        push Not at hall
        rcases hall with ⟨j, hj⟩
        refine ⟨ψP j, fun x₁ x₂ hx => (Prod.mk.inj (hψP_inj (a₁ := (j, x₁)) (a₂ := (j, x₂)) hx)).2,
          hψP_mem j, hj⟩
    have hcase1 : ∑ SX : W → Bool, ∑ SY : W → Bool,
        (if RegBad SX then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) =
        regularFailProb k β η H.l m := by
      have hfac : ∀ SX : W → Bool,
          ∑ SY : W → Bool, (if RegBad SX then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) =
            if RegBad SX then bernoulliWeight pX SX else 0 := by
        intro SX; split_ifs
        · rw [← Finset.mul_sum, bernoulli_sum_eq_one, mul_one]
        · simp
      simp_rw [hfac]
      unfold regularFailProb
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun SX _ => ?_
      split_ifs <;> rfl
    let wPair : (W → Bool) × (W → Bool) → ℝ := fun S => bernoulliWeight pX S.1 * bernoulliWeight pY S.2
    have hwPair_nn : ∀ S, 0 ≤ wPair S := fun S =>
      mul_nonneg (bernoulliWeight_nonneg hpX0 hpX1 S.1) (bernoulliWeight_nonneg hpY0 hpY1 S.2)
    have hsplit : (∑ SX : W → Bool, ∑ SY : W → Bool,
        if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
            IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ then wPair (SX, SY) else 0) ≤
        regularFailProb k β η H.l m +
          ∑ S ∈ Finset.univ.filter Case2, wPair S := by
      rw [← hcase1, Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun SX _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun SY _ => ?_
      split_ifs with h0 h1 h2
      · linarith [hwPair_nn (SX, SY)]
      · linarith
      · linarith
      · exfalso; rcases hcopy_split SX SY h0 with h | h <;> contradiction
      all_goals linarith [hwPair_nn (SX, SY)]
    have hcase2 : ∑ S ∈ Finset.univ.filter Case2, wPair S ≤
        (2 : ℝ) ^ (-((9 * δ / 16) * (m : ℝ))) := by
      let Pset := Finset.univ.filter GoodP
      let Fset : Finset (Fin m → Selector k) := Finset.univ
      let Eset := Finset.univ.filter GoodE
      have hcount_V : ∀ ψP ∈ Pset, ∀ fs ∈ Fset, ∀ Es ∈ Eset,
          ((Finset.univ.filter (CompatV ψP fs Es)).card : ℝ) ≤
            (2 : ℝ) ^ ((m : ℝ) * (H.M : ℝ) * (K * τ + (K - s + δ / 4))) := by
        intro ψP hψP fs _ Es hEs
        exact criterion_count_V hr δ τ hδ0 hδ1 hk_alpha H hl hM hp1 ψP
          (Finset.mem_filter.mp hψP).2.2 fs Es (Finset.mem_filter.mp hEs).2
      let hitSet : (Fin r → Fin H.l → W) → (Fin H.M → W) → Finset ((W → Bool) × (W → Bool)) :=
        fun ψP ψV => Finset.univ.filter fun S : (W → Bool) × (W → Bool) =>
          (∀ u ∈ Finset.univ.image (Function.uncurry ψP), S.1 u = true) ∧
          (∀ v ∈ Finset.univ.image ψV, S.2 v = true)
      have hcov : Finset.univ.filter Case2 ⊆
          (Pset ×ˢ (Fset ×ˢ Eset)).biUnion fun q =>
            (Finset.univ.filter (CompatV q.1 q.2.1 q.2.2)).biUnion fun ψV => hitSet q.1 ψV := by
        intro S hS
        rcases (Finset.mem_filter.mp hS).2 with ⟨ψP, fs, Es, ψV, hP, hE, hV, hS1, hS2⟩
        refine Finset.mem_biUnion.mpr ⟨(ψP, fs, Es),
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩,
            Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩⟩,
          Finset.mem_biUnion.mpr ⟨ψV, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV⟩, by
            simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, ?_⟩
            · intro u hu; rcases Finset.mem_image.mp hu with ⟨⟨j, x⟩, _, rfl⟩; exact hS1 j x
            · intro v hv; rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hS2 i⟩⟩
      have hP_card : (Pset.card : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * (K * (r : ℝ) * (H.l : ℝ))) := by
        have h1 : (Pset.card : ℝ) ≤ (Fintype.card (Fin r → Fin H.l → W) : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_univ _)
        refine h1.trans_eq ?_
        simp only [W, Fintype.card_fun, card_alpha, Fintype.card_fin, ← pow_mul, Nat.cast_pow,
          Nat.cast_ofNat, ← Real.rpow_natCast, K]
        congr 1; push_cast; ring
      have hF_card : (Fset.card : ℝ) = (2 : ℝ) ^ ((m : ℝ) * (2 ^ k : ℝ)) := by
        simp only [Fset, Selector, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Nat.cast_mul]
        congr 1; ring
      have hE_card : (Eset.card : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * (H.M : ℝ) * binEnt τ) := by
        have heq : Eset.card = ∏ _c : Fin m,
            (Finset.univ.filter fun I : Finset (Fin H.M) => (I.card : ℝ) ≤ τ * (H.M : ℝ)).card := by
          rw [← card_pi_subset_bound]; congr 1
          ext Es; rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, GoodE, Finset.mem_filter]
        rw [heq, Finset.prod_const, Finset.card_fin, Nat.cast_pow]
        calc _ ≤ ((2 : ℝ) ^ (binEnt τ * (H.M : ℝ))) ^ m :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (card_subsets_le_binEnt hτ0 hτ1) m
          _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      set B_V := (2 : ℝ) ^ ((m : ℝ) * (H.M : ℝ) * (K * τ + (K - s + δ / 4)))
      calc ∑ S ∈ Finset.univ.filter Case2, wPair S
          ≤ ∑ q ∈ Pset ×ˢ (Fset ×ˢ Eset),
              ∑ ψV ∈ Finset.univ.filter (CompatV q.1 q.2.1 q.2.2),
                ∑ S ∈ hitSet q.1 ψV, wPair S := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg hcov fun S _ _ => hwPair_nn S).trans ?_
            refine (sum_biUnion_le_sum_nonneg _ _ hwPair_nn).trans ?_
            exact Finset.sum_le_sum fun _ _ => sum_biUnion_le_sum_nonneg _ _ hwPair_nn
        _ ≤ ∑ q ∈ Pset ×ˢ (Fset ×ˢ Eset), B_V * (pX ^ (r * H.l) * pY ^ H.M) := by
            refine Finset.sum_le_sum fun ⟨ψP, fs, Es⟩ hq => ?_
            have hψP := (Finset.mem_product.mp hq).1
            have hfs := (Finset.mem_product.mp (Finset.mem_product.mp hq).2).1
            have hEs := (Finset.mem_product.mp (Finset.mem_product.mp hq).2).2
            have hψP_inj := (Finset.mem_filter.mp hψP).2.1
            have hinner : ∑ ψV ∈ Finset.univ.filter (CompatV ψP fs Es),
                ∑ S ∈ hitSet ψP ψV, wPair S =
                ((Finset.univ.filter (CompatV ψP fs Es)).card : ℝ) * (pX ^ (r * H.l) * pY ^ H.M) := by
              have hterm : ∀ ψV ∈ Finset.univ.filter (CompatV ψP fs Es),
                  ∑ S ∈ hitSet ψP ψV, wPair S = pX ^ (r * H.l) * pY ^ H.M := by
                intro ψV hψV
                have hw := bernoulli_pair_filter_all_true
                  (Finset.univ.image (Function.uncurry ψP)) (Finset.univ.image ψV) pX pY
                have hhit : ∑ S ∈ hitSet ψP ψV, wPair S =
                    pX ^ (Finset.univ.image (Function.uncurry ψP)).card *
                    pY ^ (Finset.univ.image ψV).card := by
                  rw [← hw]
                  refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext S; simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hhit, Finset.card_image_of_injective _ hψP_inj,
                  Finset.card_image_of_injective _ (Finset.mem_filter.mp hψV).2.1]
                simp
              rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            rw [hinner]
            exact mul_le_mul_of_nonneg_right (hcount_V ψP hψP fs hfs Es hEs)
              (mul_nonneg (pow_nonneg hpX0 _) (pow_nonneg hpY0 _))
        _ = (Pset.card : ℝ) * (Fset.card : ℝ) * (Eset.card : ℝ) * B_V *
              (pX ^ (r * H.l) * pY ^ H.M) := by
            simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]; ring
        _ ≤ (2 : ℝ) ^ ((m : ℝ) * (K * (r : ℝ) * (H.l : ℝ))) *
              (2 : ℝ) ^ ((m : ℝ) * (2 ^ k : ℝ)) *
              (2 : ℝ) ^ ((m : ℝ) * (H.M : ℝ) * binEnt τ) *
              B_V * (pX ^ (r * H.l) * pY ^ H.M) := by
            gcongr
            exact hF_card.le
        _ = (2 : ℝ) ^ ((m : ℝ) * ((β * (r : ℝ) * (H.l : ℝ) + (2 ^ k : ℝ)) +
              (H.M : ℝ) * ((binEnt τ + K * τ) + (α - s) + δ / 4))) := by
            have hpX_pow : pX ^ (r * H.l) = (2 : ℝ) ^ ((m : ℝ) * ((β - K) * (r : ℝ) * (H.l : ℝ))) := by
              simp only [pX]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; push_cast; ring
            have hpY_pow : pY ^ H.M = (2 : ℝ) ^ ((m : ℝ) * ((α - K) * (H.M : ℝ))) := by
              simp only [pY]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring
            rw [hpX_pow, hpY_pow]
            simp only [B_V, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
        _ ≤ (2 : ℝ) ^ (-((9 * δ / 16) * (m : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hcoef : (β * (r : ℝ) * (H.l : ℝ) + (2 ^ k : ℝ)) +
                (H.M : ℝ) * ((binEnt τ + K * τ) + (α - s) + δ / 4) ≤ -(9 * δ / 16) := by
              have h1 : (binEnt τ + K * τ) + (α - s) + δ / 4 ≤ -(11 * δ / 16) := by
                simp only [α, K] at hτ ⊢; linarith
              nlinarith
            nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  refine squeeze_zero (fun m => ?_) hbound ?_
  · refine Finset.sum_nonneg fun SX _ => Finset.sum_nonneg fun SY _ => ?_
    split_ifs
    · refine mul_nonneg (bernoulliWeight_nonneg (by positivity) ?_ SX)
        (bernoulliWeight_nonneg (by positivity) ?_ SY) <;>
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
    · exact le_rfl
  · simpa using hreg.add (two_rpow_neg_tendsto_zero (show 0 < 9 * δ / 16 by positivity))

/-- Lemma 6 (Section 3.3): quantified cutoff form matching `(L7)`, `Prop1`, `Prop2`. -/
theorem lemma_criterion (r : ℕ) (hr : 1 ≤ r) (δ β : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hβ0 : 0 < β) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∃ l₀ : ℕ, 1 ≤ l₀ ∧ ∀ τ : ℝ, 0 < τ → τ < 1 / 2 →
        binEnt τ + (k + 1 : ℝ) * τ ≤ δ / 16 →
        ∀ H : StructureL_r r, l₀ ≤ H.l → 1 ≤ H.M →
          β * (r : ℝ) * (H.l : ℝ) + (2 : ℝ) ^ k ≤ δ * (H.M : ℝ) / 8 →
          H.Prop1 k δ → H.Prop2 k τ →
          Filter.Tendsto (fun m : ℕ =>
            open Classical in
            ∑ SX : (Fin m → Alpha k) → Bool, ∑ SY : (Fin m → Alpha k) → Bool,
              if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
                  IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ then
                bernoulliWeight ((2 : ℝ) ^ ((β - (k + 1 : ℝ)) * (m : ℝ))) SX *
                  bernoulliWeight ((2 : ℝ) ^ ((((r : ℝ) + 1) - δ - (k + 1 : ℝ)) * (m : ℝ))) SY
              else 0) Filter.atTop (nhds 0) := by
  set s : ℝ := (r : ℝ) + 1
  set η : ℝ := δ / (32 * s ^ 2)
  have hs2 : 2 ≤ s := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 2 := by
    simp only [η]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨ka, hka⟩ := lemma_alphabet r hr δ hδ0 hδ1
  obtain ⟨kb, hkb⟩ := exists_nat_gt (max (max β s) (2 * (β + 4) / η ^ 2))
  refine ⟨max (max ka kb) 1, le_max_right _ _, fun k hk => ?_⟩
  have hk_ka : ka ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_kb : kb ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkr : max (max β s) (2 * (β + 4) / η ^ 2) < (k : ℝ) := lt_of_lt_of_le hkb (by exact_mod_cast hk_kb)
  have hβK : β < (k + 1 : ℝ) := by linarith [le_trans (le_max_left β s) (le_max_left _ (2 * (β + 4) / η ^ 2))]
  have hαK : s - δ < (k + 1 : ℝ) := by linarith [le_trans (le_max_right β s) (le_max_left _ (2 * (β + 4) / η ^ 2))]
  have hηk : β + 4 < η ^ 2 * (k : ℝ) / 2 := by
    have h2 : 2 * (β + 4) / η ^ 2 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hkr
    rw [div_lt_iff₀ (sq_pos_of_pos hη0)] at h2
    linarith
  obtain ⟨l₀, hl₀, hreg⟩ := lemma_regular_tendsto k hk1 η hη0 hη1 β hβ0 hβK hηk
  refine ⟨l₀, hl₀, fun τ hτ0 hτ1 hτ H hl hM hL7 hp1 hp2 => ?_⟩
  exact lemma_criterion_of r k hr δ β τ hδ0 hδ1 hβ0 hβK hαK hτ0 hτ1 hτ
    (hka k hk_ka) H (le_trans hl₀ hl) hM (hreg H.l hl) hL7 hp1 hp2

private lemma copy_oriented_of_connected {r : ℕ} {V₁ V₂ : Type*}
    (H : StructureL_r r) (hconn : H.toLayeredGraph.toSimpleGraph.Connected) (hM : 1 ≤ H.M)
    (G : BipGraph V₁ V₂) (φ : H.toLayeredGraph.toSimpleGraph.Copy G.toSimpleGraph) :
    IsOrientedL_rCopy H G φ ∨
      IsOrientedL_rCopy H ⟨fun v u => G.adj u v⟩
        { toHom :=
            { toFun := fun u => (Equiv.sumComm V₁ V₂) (φ u)
              map_rel' := by
                intro u v huv
                have h := φ.toHom.map_rel' huv
                change G.toSimpleGraph.Adj (φ u) (φ v) at h
                cases hu : φ u <;> cases hv : φ v <;> simp_all [BipGraph.toSimpleGraph] }
          injective' := (Equiv.sumComm V₁ V₂).injective.comp φ.injective } := by
  have hstep : ∀ {u v : H.toLayeredGraph.Vert}, H.toLayeredGraph.toSimpleGraph.Adj u v →
      ((φ u).isLeft = decide (u.1.val % 2 = 0) ↔ (φ v).isLeft = decide (v.1.val % 2 = 0)) := by
    intro u v huv
    have hpar : decide (u.1.val % 2 = 0) ≠ decide (v.1.val % 2 = 0) := by
      rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
      rcases huv with ⟨k, hi, hj, _⟩ | ⟨k, hi, hj, _⟩ <;>
      · have hi' := congrArg Fin.val hi; have hj' := congrArg Fin.val hj
        simp only [Fin.val_castSucc, Fin.val_succ] at hi' hj'
        intro h; have := congrArg (· = true) h; simp [hi', hj'] at this; omega
    have hside : (φ u).isLeft ≠ (φ v).isLeft := by
      have h := φ.toHom.map_rel' huv
      change G.toSimpleGraph.Adj (φ u) (φ v) at h
      cases hu : φ u <;> cases hv : φ v <;> simp_all [BipGraph.toSimpleGraph]
    cases ha : (φ u).isLeft <;> cases hb : (φ v).isLeft <;>
      cases hc : decide (u.1.val % 2 = 0) <;> cases hd : decide (v.1.val % 2 = 0) <;> simp_all
  have hwalk : ∀ {u v : H.toLayeredGraph.Vert}, H.toLayeredGraph.toSimpleGraph.Walk u v →
      ((φ u).isLeft = decide (u.1.val % 2 = 0) ↔ (φ v).isLeft = decide (v.1.val % 2 = 0)) := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hstep h).trans ih
  let u₀ : H.toLayeredGraph.Vert := H.vVert ⟨0, by omega⟩
  by_cases h0 : (φ u₀).isLeft = decide (u₀.1.val % 2 = 0)
  · left
    intro u
    have hu := (hwalk (hconn u₀ u).some).mp h0
    split_ifs with hev
    · cases hφ : φ u with
      | inl a => exact ⟨a, rfl⟩
      | inr b => simp [hφ, hev] at hu
    · cases hφ : φ u with
      | inl a => simp [hφ, hev] at hu
      | inr b => exact ⟨b, rfl⟩
  · right
    intro u
    have hu : (φ u).isLeft ≠ decide (u.1.val % 2 = 0) := fun h =>
      h0 ((hwalk (hconn u₀ u).some).mpr h)
    change if u.1.val % 2 = 0 then (∃ a, Equiv.sumComm V₁ V₂ (φ u) = Sum.inl a) else (∃ b, Equiv.sumComm V₁ V₂ (φ u) = Sum.inr b)
    split_ifs with hev
    · cases hφ : φ u with
      | inl a => simp [hφ, hev] at hu
      | inr b => exact ⟨b, rfl⟩
    · cases hφ : φ u with
      | inl a => exact ⟨a, rfl⟩
      | inr b => simp [hφ, hev] at hu

/-- Existence of a clean thinned product host satisfying `(L6)` and avoiding oriented copies of `H`
    (and all copies of `H` when `β = (r + 1) - δ` and `H` is connected). -/
private lemma exists_flipped_thinned_copy {r k m : ℕ} (H : StructureL_r r)
    (hconn : H.toLayeredGraph.toSimpleGraph.Connected) (hM : 1 ≤ H.M)
    (SX SY : (Fin m → Alpha k) → Bool)
    (hno : ¬ ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
      IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ)
    (φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph) :
    ∃ φ' : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SY SX).toSimpleGraph,
      IsOrientedL_rCopy H (thinnedProductGraph SY SX) φ' := by
  rcases copy_oriented_of_connected H hconn hM (thinnedProductGraph SX SY) φ with hL | hR
  · exact absurd ⟨φ, hL⟩ hno
  · refine ⟨{ toHom :=
                { toFun := fun u => Equiv.sumComm _ _ (φ u)
                  map_rel' := by
                    intro u v huv
                    have h := φ.toHom.map_rel' huv
                    change (thinnedProductGraph SX SY).toSimpleGraph.Adj (φ u) (φ v) at h
                    cases hu : φ u with
                    | inl a =>
                      cases hv : φ v with
                      | inl b => rw [hu, hv] at h; exact h.elim
                      | inr b =>
                        rw [hu, hv] at h
                        exact fun c => alphaAdj_symm (h c)
                    | inr a =>
                      cases hv : φ v with
                      | inl b =>
                        rw [hu, hv] at h
                        exact fun c => alphaAdj_symm (h c)
                      | inr b => rw [hu, hv] at h; exact h.elim }
              injective' := (Equiv.sumComm _ _).injective.comp φ.injective }, hR⟩

theorem exists_clean_thinned_host (r k : ℕ) (hr : 1 ≤ r) (δ β τ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hβ0 : 0 < β) (hβK : β < (k + 1 : ℝ)) (hαK : ((r : ℝ) + 1) - δ < (k + 1 : ℝ))
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2) (hτ : binEnt τ + (k + 1 : ℝ) * τ ≤ δ / 16)
    (hk_alpha : ∀ (μ : Fin r → Alpha k → ℝ),
      (∀ j : Fin r, IsRegularDist (δ / (32 * ((r : ℝ) + 1) ^ 2)) (μ j)) →
      ∀ f : Selector k,
        ∑ T : Fin r → Alpha k, (∏ j : Fin r, μ j (T j)) * selectorPhi f T ≤
          (k + 1 : ℝ) - ((r : ℝ) + 1) + δ / 16 +
            (r : ℝ) * ((r : ℝ) + 1) * (δ / (32 * ((r : ℝ) + 1) ^ 2)))
    (H : StructureL_r r) (hl : 1 ≤ H.l) (hM : 1 ≤ H.M)
    (hreg : Filter.Tendsto (regularFailProb k β (δ / (32 * ((r : ℝ) + 1) ^ 2)) H.l)
      Filter.atTop (nhds 0))
    (hL7 : β * (r : ℝ) * (H.l : ℝ) + (2 : ℝ) ^ k ≤ δ * (H.M : ℝ) / 8)
    (hp1 : H.Prop1 k δ) (hp2 : H.Prop2 k τ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ SX SY : (Fin m → Alpha k) → Bool,
        HostOrderCheck (((r : ℝ) + 1) - δ) β SX SY ∧
        (¬ ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
          IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ) ∧
        (β = ((r : ℝ) + 1) - δ → H.toLayeredGraph.toSimpleGraph.Connected →
          IsHFree H.toLayeredGraph.toSimpleGraph (thinnedProductGraph SX SY).toSimpleGraph) := by
  set α : ℝ := ((r : ℝ) + 1) - δ
  set K : ℝ := (k + 1 : ℝ)
  have hα0 : 0 < α := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hαβ : 1 < α + β := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have ht_ord := hostOrderCheck_tendsto k α β hα0 hβ0 hαβ hαK hβK
  have ht_crit := lemma_criterion_of r k hr δ β τ hδ0 hδ1 hβ0 hβK hαK hτ0 hτ1 hτ
    hk_alpha H hl hM hreg hL7 hp1 hp2
  have hev1 : ∀ᶠ m in Filter.atTop,
      (open Classical in
        ∑ SX : (Fin m → Alpha k) → Bool, ∑ SY : (Fin m → Alpha k) → Bool,
          if ¬ HostOrderCheck α β SX SY then
            bernoulliWeight ((2 : ℝ) ^ ((β - K) * (m : ℝ))) SX *
              bernoulliWeight ((2 : ℝ) ^ ((α - K) * (m : ℝ))) SY
          else 0) < 1 / 4 := ht_ord.eventually (gt_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ m in Filter.atTop,
      (open Classical in
        ∑ SX : (Fin m → Alpha k) → Bool, ∑ SY : (Fin m → Alpha k) → Bool,
          if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
              IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ then
            bernoulliWeight ((2 : ℝ) ^ ((β - K) * (m : ℝ))) SX *
              bernoulliWeight ((2 : ℝ) ^ ((α - K) * (m : ℝ))) SY
          else 0) < 1 / 4 := ht_crit.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨m₀, fun m hm => ?_⟩
  rcases hm₀ m hm with ⟨h1, h2⟩
  set pX : ℝ := (2 : ℝ) ^ ((β - K) * (m : ℝ))
  set pY : ℝ := (2 : ℝ) ^ ((α - K) * (m : ℝ))
  have hpX0 : 0 ≤ pX := by positivity
  have hpY0 : 0 ≤ pY := by positivity
  have hpX1 : pX ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  have hpY1 : pY ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _))
  set W := Fin m → Alpha k
  have htot : ∑ SX : W → Bool, ∑ SY : W → Bool,
      bernoulliWeight pX SX * bernoulliWeight pY SY = 1 := by
    simp_rw [← Finset.mul_sum, bernoulli_sum_eq_one, mul_one, bernoulli_sum_eq_one]
  by_cases hβα : β = α
  · have h3 : (∑ SX : W → Bool, ∑ SY : W → Bool,
        if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SY SX).toSimpleGraph,
            IsOrientedL_rCopy H (thinnedProductGraph SY SX) φ then
          bernoulliWeight pX SX * bernoulliWeight pY SY else 0) < 1 / 4 := by
      rw [Finset.sum_comm]
      have heq : pX = pY := by simp only [pX, pY, hβα]
      rw [heq] at h2 ⊢
      refine (Finset.sum_congr rfl fun SY _ => Finset.sum_congr rfl fun SX _ => ?_).trans_lt h2
      split_ifs <;> simp [mul_comm]
    by_contra hnone
    push Not at hnone
    have hle : (1 : ℝ) ≤
        (∑ SX : W → Bool, ∑ SY : W → Bool,
          if ¬ HostOrderCheck α β SX SY then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) +
        (∑ SX : W → Bool, ∑ SY : W → Bool,
          if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
              IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ then
            bernoulliWeight pX SX * bernoulliWeight pY SY else 0) +
        (∑ SX : W → Bool, ∑ SY : W → Bool,
          if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SY SX).toSimpleGraph,
              IsOrientedL_rCopy H (thinnedProductGraph SY SX) φ then
            bernoulliWeight pX SX * bernoulliWeight pY SY else 0) := by
      rw [← htot, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun SX _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun SY _ => ?_
      have hw := mul_nonneg (bernoulliWeight_nonneg hpX0 hpX1 SX) (bernoulliWeight_nonneg hpY0 hpY1 SY)
      by_cases ha : HostOrderCheck α β SX SY
      · by_cases hb : ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
            IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ
        · simp only [ha, not_true_eq_false, ↓reduceIte, hb, zero_add]
          split_ifs <;> linarith
        · rcases hnone SX SY ha (fun φ h => hb ⟨φ, h⟩) with ⟨_, hconn, hnotfree⟩
          rw [IsHFree, not_isEmpty_iff] at hnotfree
          rcases hnotfree with ⟨φ⟩
          have hc := exists_flipped_thinned_copy H hconn hM SX SY hb φ
          simp only [ha, not_true_eq_false, ↓reduceIte, hb, hc]; linarith
      · simp only [ha, not_false_eq_true, ↓reduceIte]
        split_ifs <;> linarith
    linarith
  · by_contra hnone
    push Not at hnone
    have hle : (1 : ℝ) ≤
        (∑ SX : W → Bool, ∑ SY : W → Bool,
          if ¬ HostOrderCheck α β SX SY then bernoulliWeight pX SX * bernoulliWeight pY SY else 0) +
        (∑ SX : W → Bool, ∑ SY : W → Bool,
          if ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
              IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ then
            bernoulliWeight pX SX * bernoulliWeight pY SY else 0) := by
      rw [← htot, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun SX _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun SY _ => ?_
      have hw := mul_nonneg (bernoulliWeight_nonneg hpX0 hpX1 SX) (bernoulliWeight_nonneg hpY0 hpY1 SY)
      by_cases ha : HostOrderCheck α β SX SY
      · by_cases hb : ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy (thinnedProductGraph SX SY).toSimpleGraph,
            IsOrientedL_rCopy H (thinnedProductGraph SX SY) φ
        · simp only [ha, not_true_eq_false, ↓reduceIte, hb]; linarith
        · exact absurd (hnone SX SY ha (fun φ h => hb ⟨φ, h⟩)).1 hβα
      · simp only [ha, not_false_eq_true, ↓reduceIte]
        split_ifs <;> linarith
    linarith

/-! ### Part 4: Azuma–Hoeffding inequality on independent uniform permutations -/

private noncomputable def meanUniv {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a : α, f a) / (Fintype.card α : ℝ)

private lemma meanUniv_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    meanUniv (fun _ : α => c) = c := by
  simp only [meanUniv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private lemma meanUniv_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    meanUniv (fun a => f a - g a) = meanUniv f - meanUniv g := by
  simp only [meanUniv, Finset.sum_sub_distrib, sub_div]

private lemma meanUniv_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    meanUniv (fun a => f a + g a) = meanUniv f + meanUniv g := by
  simp only [meanUniv, Finset.sum_add_distrib, add_div]

private lemma meanUniv_mul_const {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ) :
    meanUniv (fun a => f a * c) = meanUniv f * c := by
  simp only [meanUniv, ← Finset.sum_mul, mul_div_right_comm]

private lemma meanUniv_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    meanUniv (fun a => c * f a) = c * meanUniv f := by
  simp only [meanUniv, ← Finset.mul_sum, mul_div_assoc]

private lemma meanUniv_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    meanUniv f ≤ meanUniv g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

private lemma abs_meanUniv_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (h : ∀ a, |f a| ≤ c) : |meanUniv f| ≤ c := by
  have hc : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [meanUniv, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc |∑ a : α, f a| ≤ ∑ a : α, |f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : α, c := Finset.sum_le_sum fun a _ => h a
    _ = c * (Fintype.card α : ℝ) := by simp [mul_comm]

private lemma half_exp_add_neg_le (y : ℝ) :
    (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2 / 2) := by
  suffices hnn : ∀ t : ℝ, 0 ≤ t → (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 y with hy | hy
    · exact hnn y hy
    · have := hnn (-y) (by linarith); rwa [neg_neg, neg_sq, add_comm] at this
  have hhd_c : ∀ x : ℝ, HasDerivAt (fun z => (Real.exp z + Real.exp (-z)) / 2)
      ((Real.exp x - Real.exp (-x)) / 2) x := by
    intro x
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun z => Real.exp (-z)) (Real.exp (-x) * -1) x :=
      HasDerivAt.comp x (Real.hasDerivAt_exp (-x)) (hasDerivAt_neg x)
    convert (h1.add h2).div_const 2 using 1; ring
  have hhd_s : ∀ x : ℝ, HasDerivAt (fun z => (Real.exp z - Real.exp (-z)) / 2)
      ((Real.exp x + Real.exp (-x)) / 2) x := by
    intro x
    have h1 := Real.hasDerivAt_exp x
    have h2 : HasDerivAt (fun z => Real.exp (-z)) (Real.exp (-x) * -1) x :=
      HasDerivAt.comp x (Real.hasDerivAt_exp (-x)) (hasDerivAt_neg x)
    convert (h1.sub h2).div_const 2 using 1; ring
  have hsinh : ∀ u : ℝ, 0 ≤ u →
      (Real.exp u - Real.exp (-u)) / 2 ≤ u * ((Real.exp u + Real.exp (-u)) / 2) := by
    let q : ℝ → ℝ := fun z =>
      z * ((Real.exp z + Real.exp (-z)) / 2) - (Real.exp z - Real.exp (-z)) / 2
    have hqd : ∀ z : ℝ, HasDerivAt q (z * ((Real.exp z - Real.exp (-z)) / 2)) z := by
      intro z
      have hr := ((hasDerivAt_id z).mul (hhd_c z)).sub (hhd_s z)
      have hr' : HasDerivAt q (1 * ((Real.exp z + Real.exp (-z)) / 2) +
          z * ((Real.exp z - Real.exp (-z)) / 2) - (Real.exp z + Real.exp (-z)) / 2) z := hr
      exact hr'.congr_deriv (by ring)
    have hqm : MonotoneOn q (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun z => (hqd z).continuousAt).continuousOn
        (fun z _ => (hqd z).differentiableAt.differentiableWithinAt)
        fun z hz => by
          have hz' : 0 ≤ z := le_of_lt (by simpa [interior_Ici] using hz)
          rw [(hqd z).deriv]
          have : Real.exp (-z) ≤ Real.exp z := Real.exp_le_exp.mpr (by linarith)
          nlinarith
    intro u hu
    have h0 := hqm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) hu hu
    simp only [q, zero_mul, neg_zero, Real.exp_zero, sub_self, zero_div] at h0
    linarith
  intro t ht
  let h : ℝ → ℝ := fun z => z ^ 2 / 2 - Real.log ((Real.exp z + Real.exp (-z)) / 2)
  have hcpos : ∀ z : ℝ, 0 < (Real.exp z + Real.exp (-z)) / 2 := fun z => by positivity
  have hhd : ∀ z : ℝ, HasDerivAt h
      (z - ((Real.exp z - Real.exp (-z)) / 2) / ((Real.exp z + Real.exp (-z)) / 2)) z := by
    intro z
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) z z := by
      convert (hasDerivAt_pow 2 z).div_const 2 using 1; ring
    exact h1.sub ((hhd_c z).log (hcpos z).ne')
  have hhm : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun z => (hhd z).continuousAt).continuousOn
      (fun z _ => (hhd z).differentiableAt.differentiableWithinAt)
      fun z hz => by
        have hz' : 0 ≤ z := le_of_lt (by simpa [interior_Ici] using hz)
        rw [(hhd z).deriv, sub_nonneg, div_le_iff₀ (hcpos z)]
        exact hsinh z hz'
  have h0 := hhm (Set.mem_Ici.mpr (le_refl (0 : ℝ))) ht ht
  simp only [h, neg_zero, Real.exp_zero] at h0
  norm_num at h0
  calc (Real.exp t + Real.exp (-t)) / 2
      = Real.exp (Real.log ((Real.exp t + Real.exp (-t)) / 2)) := (Real.exp_log (hcpos t)).symm
    _ ≤ Real.exp (t ^ 2 / 2) := Real.exp_le_exp.mpr h0

private lemma hoeffding_symm {α : Type*} [Fintype α] [Nonempty α]
    (x : α → ℝ) (c s : ℝ) (hc : 0 < c) (hx : ∀ a, |x a| ≤ c) (hmean : meanUniv x = 0) :
    meanUniv (fun a => Real.exp (s * x a)) ≤ Real.exp (s ^ 2 * c ^ 2 / 2) := by
  have hexp_conv : ∀ (p q u v : ℝ), 0 ≤ p → 0 ≤ q → p + q = 1 →
      Real.exp (p * u + q * v) ≤ p * Real.exp u + q * Real.exp v := by
    intro p q u v hp hq hpq
    let w : Bool → ℝ := fun b => if b then p else q
    let g : Bool → ℝ := fun b => if b then Real.exp u else Real.exp v
    have hj := logb_jensen w g (fun b => by cases b <;> simp [w, hp, hq])
      (by simp [w, hpq]) (fun b => by cases b <;> simp [g, Real.exp_pos])
    simp only [Fintype.sum_bool, w, g, ↓reduceIte, Bool.false_eq_true, Real.logb, Real.log_exp] at hj
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum_pos : 0 < p * Real.exp u + q * Real.exp v := by
      have : 0 < p ∨ 0 < q := by by_contra h; push Not at h; linarith
      rcases this with h | h <;> nlinarith [Real.exp_pos u, Real.exp_pos v]
    have hle : p * u + q * v ≤ Real.log (p * Real.exp u + q * Real.exp v) := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hlog2] at hj
      exact hj
    calc Real.exp (p * u + q * v) ≤ Real.exp (Real.log (p * Real.exp u + q * Real.exp v)) :=
          Real.exp_le_exp.mpr hle
      _ = p * Real.exp u + q * Real.exp v := Real.exp_log hsum_pos
  have hpt : ∀ a : α, Real.exp (s * x a) ≤
      (1 + x a / c) / 2 * Real.exp (s * c) + (1 - x a / c) / 2 * Real.exp (-(s * c)) := by
    intro a
    have hxa := abs_le.mp (hx a)
    have hp1 : 0 ≤ (1 + x a / c) / 2 := by
      have : -1 ≤ x a / c := by rw [le_div_iff₀ hc]; linarith
      linarith
    have hp2 : 0 ≤ (1 - x a / c) / 2 := by
      have : x a / c ≤ 1 := by rw [div_le_iff₀ hc]; linarith
      linarith
    have h := hexp_conv ((1 + x a / c) / 2) ((1 - x a / c) / 2) (s * c) (-(s * c)) hp1 hp2 (by ring)
    rwa [show (1 + x a / c) / 2 * (s * c) + (1 - x a / c) / 2 * -(s * c) = s * x a by
      field_simp; ring] at h
  calc meanUniv (fun a => Real.exp (s * x a))
      ≤ meanUniv (fun a =>
          (1 + x a / c) / 2 * Real.exp (s * c) + (1 - x a / c) / 2 * Real.exp (-(s * c))) :=
        meanUniv_mono hpt
    _ = meanUniv (fun a => (Real.exp (s * c) + Real.exp (-(s * c))) / 2 +
          x a * ((Real.exp (s * c) - Real.exp (-(s * c))) / (2 * c))) := by
        congr 1; funext a; field_simp; ring
    _ = (Real.exp (s * c) + Real.exp (-(s * c))) / 2 := by
        rw [meanUniv_add, meanUniv_const, meanUniv_mul_const, hmean, zero_mul, add_zero]
    _ ≤ Real.exp ((s * c) ^ 2 / 2) := half_exp_add_neg_le (s * c)
    _ = Real.exp (s ^ 2 * c ^ 2 / 2) := by ring_nf

private lemma perm_mgf_single (n : ℕ) :
    ∀ (G : Equiv.Perm (Fin n) → ℝ) (c s : ℝ), 0 < c →
      (∀ (σ : Equiv.Perm (Fin n)) (x y : Fin n), |G (σ * Equiv.swap x y) - G σ| ≤ c) →
      meanUniv (fun σ => Real.exp (s * G σ)) ≤
        Real.exp (s ^ 2 * c ^ 2 * (n : ℝ) / 2) * Real.exp (s * meanUniv G) := by
  induction n with
  | zero =>
    intro G c s _ _
    simp [meanUniv]
  | succ m ih =>
    intro G c s hc hswap
    let lift : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + 1)) := fun τ =>
      Equiv.Perm.decomposeFin.symm (0, τ)
    have hbij : ∀ (f : Equiv.Perm (Fin (m + 1)) → ℝ),
        meanUniv f = meanUniv (fun a : Fin (m + 1) =>
          meanUniv (fun τ : Equiv.Perm (Fin m) => f (Equiv.swap 0 a * lift τ))) := by
      intro f
      have hdecomp : ∑ σ : Equiv.Perm (Fin (m + 1)), f σ =
          ∑ a : Fin (m + 1), ∑ τ : Equiv.Perm (Fin m), f (Equiv.swap 0 a * lift τ) := by
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm]
        refine Finset.sum_congr rfl fun ⟨a, τ⟩ _ => ?_
        congr 1
        ext x
        simp only [lift, Equiv.Perm.coe_mul, Function.comp_apply]
        cases x using Fin.cases with
        | zero => simp [Equiv.Perm.decomposeFin_symm_apply_zero]
        | succ i =>
          simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
      simp only [meanUniv, hdecomp, ← Finset.sum_div, div_div, Fintype.card_fin,
        Fintype.card_perm, Nat.factorial_succ]
      congr 1; push_cast; ring
    have hlift_swap : ∀ (τ : Equiv.Perm (Fin m)) (x y : Fin m),
        lift (τ * Equiv.swap x y) = lift τ * Equiv.swap x.succ y.succ := by
      intro τ x y
      ext z
      cases z using Fin.cases with
      | zero =>
        simp [lift, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm]
      | succ i =>
        simp only [lift, Equiv.Perm.coe_mul, Function.comp_apply,
          Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
        by_cases hix : i = x
        · subst hix; simp
        · by_cases hiy : i = y
          · subst hiy; simp
          · simp [Equiv.swap_apply_of_ne_of_ne hix hiy,
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.ne.mpr hix) (Fin.succ_inj.ne.mpr hiy)]
    let cond : Fin (m + 1) → ℝ := fun a =>
      meanUniv (fun τ : Equiv.Perm (Fin m) => G (Equiv.swap 0 a * lift τ))
    have hcond_lip : ∀ a b : Fin (m + 1), |cond a - cond b| ≤ c := by
      intro a b
      let φ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) := fun τ =>
        (Equiv.Perm.decomposeFin (Equiv.swap b a * (Equiv.swap 0 a * lift τ))).2
      have hφ_eq : ∀ τ : Equiv.Perm (Fin m),
          Equiv.swap 0 b * lift (φ τ) = Equiv.swap a b * (Equiv.swap 0 a * lift τ) := by
        intro τ
        set σ := Equiv.swap b a * (Equiv.swap 0 a * lift τ)
        have hσ0 : σ 0 = b := by
          simp [σ, lift]
        have hd : Equiv.Perm.decomposeFin σ = (b, φ τ) := by
          refine Prod.ext ?_ rfl
          simpa [Equiv.Perm.decomposeFin] using hσ0
        have h1 : σ = Equiv.Perm.decomposeFin.symm (b, φ τ) := by
          rw [← hd, Equiv.symm_apply_apply]
        have h2 : Equiv.Perm.decomposeFin.symm (b, φ τ) = Equiv.swap 0 b * lift (φ τ) := by
          ext z; cases z using Fin.cases with
          | zero => simp [lift]
          | succ i => simp [lift]
        rw [← h2, ← h1, Equiv.swap_comm]
      have hφ_bij : Function.Bijective φ := by
        refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨?_, rfl⟩
        intro τ₁ τ₂ heq
        have h1 : Equiv.swap 0 b * lift (φ τ₁) = Equiv.swap 0 b * lift (φ τ₂) := by rw [heq]
        rw [hφ_eq, hφ_eq] at h1
        have h2 := mul_left_cancel (mul_left_cancel h1)
        exact (Prod.mk.inj (Equiv.Perm.decomposeFin.symm.injective h2)).2
      have hsum_b : ∑ τ : Equiv.Perm (Fin m), G (Equiv.swap 0 b * lift τ) =
          ∑ τ : Equiv.Perm (Fin m), G (Equiv.swap a b * (Equiv.swap 0 a * lift τ)) := by
        rw [← Equiv.sum_comp (Equiv.ofBijective φ hφ_bij)]
        exact Finset.sum_congr rfl fun τ _ => by simp [hφ_eq]
      have hdiff : cond a - cond b = meanUniv (fun τ : Equiv.Perm (Fin m) =>
          G (Equiv.swap 0 a * lift τ) - G (Equiv.swap a b * (Equiv.swap 0 a * lift τ))) := by
        simp only [cond, meanUniv, ← sub_div, ← Finset.sum_sub_distrib, hsum_b]
      rw [hdiff]
      refine abs_meanUniv_le _ c fun τ => ?_
      set σ := Equiv.swap 0 a * lift τ
      have hcomm : Equiv.swap a b * σ = σ * Equiv.swap (σ⁻¹ a) (σ⁻¹ b) := by
        ext x
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have hli : ∀ z, σ⁻¹ (σ z) = z := fun z => σ.symm_apply_apply z
        have hri : ∀ z, σ (σ⁻¹ z) = z := fun z => σ.apply_symm_apply z
        by_cases h1 : σ x = a
        · rw [h1, Equiv.swap_apply_left, show x = σ⁻¹ a from by rw [← h1, hli],
            Equiv.swap_apply_left, hri]
        · by_cases h2 : σ x = b
          · rw [h2, Equiv.swap_apply_right, show x = σ⁻¹ b from by rw [← h2, hli],
              Equiv.swap_apply_right, hri]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (fun h => h1 (by rw [h, hri]))
                (fun h => h2 (by rw [h, hri]))]
      rw [hcomm, abs_sub_comm]
      exact hswap σ (σ⁻¹ a) (σ⁻¹ b)
    have hmeanG : meanUniv G = meanUniv cond := hbij G
    have hinner : ∀ a : Fin (m + 1),
        meanUniv (fun τ : Equiv.Perm (Fin m) => Real.exp (s * G (Equiv.swap 0 a * lift τ))) ≤
          Real.exp (s ^ 2 * c ^ 2 * (m : ℝ) / 2) * Real.exp (s * cond a) := by
      intro a
      refine ih (fun τ => G (Equiv.swap 0 a * lift τ)) c s hc fun τ x y => ?_
      rw [hlift_swap, ← mul_assoc]
      exact hswap (Equiv.swap 0 a * lift τ) x.succ y.succ
    have hhoeff : meanUniv (fun a : Fin (m + 1) => Real.exp (s * (cond a - meanUniv cond))) ≤
        Real.exp (s ^ 2 * c ^ 2 / 2) := by
      refine hoeffding_symm (fun a => cond a - meanUniv cond) c s hc ?_ ?_
      · intro a
        rw [show cond a - meanUniv cond = meanUniv (fun b => cond a - cond b) by
          rw [meanUniv_sub, meanUniv_const]]
        exact abs_meanUniv_le _ c (hcond_lip a)
      · rw [meanUniv_sub, meanUniv_const, sub_self]
    calc meanUniv (fun σ => Real.exp (s * G σ))
        = meanUniv (fun a : Fin (m + 1) =>
            meanUniv (fun τ : Equiv.Perm (Fin m) => Real.exp (s * G (Equiv.swap 0 a * lift τ)))) :=
          hbij _
      _ ≤ meanUniv (fun a : Fin (m + 1) =>
            Real.exp (s ^ 2 * c ^ 2 * (m : ℝ) / 2) * Real.exp (s * cond a)) :=
          meanUniv_mono hinner
      _ = Real.exp (s ^ 2 * c ^ 2 * (m : ℝ) / 2) *
            (Real.exp (s * meanUniv cond) *
              meanUniv (fun a : Fin (m + 1) => Real.exp (s * (cond a - meanUniv cond)))) := by
          rw [meanUniv_const_mul, ← meanUniv_const_mul (Real.exp (s * meanUniv cond))]
          congr 2; funext a; rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (s ^ 2 * c ^ 2 * (m : ℝ) / 2) *
            (Real.exp (s * meanUniv cond) * Real.exp (s ^ 2 * c ^ 2 / 2)) := by
          gcongr
      _ = Real.exp (s ^ 2 * c ^ 2 * ((m + 1 : ℕ) : ℝ) / 2) * Real.exp (s * meanUniv G) := by
          rw [← hmeanG, mul_comm (Real.exp (s * meanUniv G)), ← mul_assoc, ← Real.exp_add]
          congr 2; push_cast; ring

private lemma perm_mgf_prod (j M : ℕ) :
    ∀ (F : (Fin j → Equiv.Perm (Fin M)) → ℝ) (c s : ℝ), 0 < c →
      (∀ (π : Fin j → Equiv.Perm (Fin M)) (t : Fin j) (x y : Fin M),
        |F (Function.update π t (π t * Equiv.swap x y)) - F π| ≤ c) →
      meanUniv (fun π => Real.exp (s * F π)) ≤
        Real.exp (s ^ 2 * c ^ 2 * ((j : ℝ) * (M : ℝ)) / 2) * Real.exp (s * meanUniv F) := by
  induction j with
  | zero =>
    intro F c s _ _
    simp only [meanUniv, Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.exp_zero, one_mul]
    have hcard : Fintype.card (Fin 0 → Equiv.Perm (Fin M)) = 1 := by simp
    have hsum : ∀ g : (Fin 0 → Equiv.Perm (Fin M)) → ℝ,
        ∑ π : Fin 0 → Equiv.Perm (Fin M), g π = g Fin.elim0 := fun g =>
      Fintype.sum_unique g |>.trans (congrArg g (funext fun i => i.elim0))
    rw [hcard, hsum, hsum]; simp
  | succ k ih =>
    intro F c s hc hswap
    let e := (Fin.consEquiv fun _ : Fin (k + 1) => Equiv.Perm (Fin M))
    have hsplit : ∀ g : (Fin (k + 1) → Equiv.Perm (Fin M)) → ℝ,
        meanUniv g = meanUniv (fun σ : Equiv.Perm (Fin M) =>
          meanUniv (fun ρ : Fin k → Equiv.Perm (Fin M) => g (Fin.cons σ ρ))) := by
      intro g
      have hs : ∑ π : Fin (k + 1) → Equiv.Perm (Fin M), g π =
          ∑ σ : Equiv.Perm (Fin M), ∑ ρ : Fin k → Equiv.Perm (Fin M), g (Fin.cons σ ρ) := by
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
        rfl
      simp only [meanUniv, hs, ← Finset.sum_div, div_div, Fintype.card_fun, Fintype.card_fin,
        pow_succ']
      congr 1; push_cast; ring
    let G : Equiv.Perm (Fin M) → ℝ := fun σ =>
      meanUniv (fun ρ : Fin k → Equiv.Perm (Fin M) => F (Fin.cons σ ρ))
    have hG_lip : ∀ (σ : Equiv.Perm (Fin M)) (x y : Fin M), |G (σ * Equiv.swap x y) - G σ| ≤ c := by
      intro σ x y
      rw [show G (σ * Equiv.swap x y) - G σ = meanUniv (fun ρ : Fin k → Equiv.Perm (Fin M) =>
          F (Fin.cons (σ * Equiv.swap x y) ρ) - F (Fin.cons σ ρ)) from (meanUniv_sub _ _).symm]
      refine abs_meanUniv_le _ c fun ρ => ?_
      have hupd : Function.update (Fin.cons σ ρ) (0 : Fin (k + 1)) ((Fin.cons σ ρ : Fin (k + 1) → Equiv.Perm (Fin M)) 0 * Equiv.swap x y) =
          Fin.cons (α := fun _ => Equiv.Perm (Fin M)) (σ * Equiv.swap x y) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp
        | succ t => simp
      rw [← hupd]
      exact hswap (Fin.cons σ ρ) 0 x y
    have hinner : ∀ σ : Equiv.Perm (Fin M),
        meanUniv (fun ρ : Fin k → Equiv.Perm (Fin M) => Real.exp (s * F (Fin.cons σ ρ))) ≤
          Real.exp (s ^ 2 * c ^ 2 * ((k : ℝ) * (M : ℝ)) / 2) * Real.exp (s * G σ) := by
      intro σ
      refine ih (fun ρ => F (Fin.cons σ ρ)) c s hc fun ρ t x y => ?_
      have hupd : Function.update (Fin.cons σ ρ) t.succ ((Fin.cons σ ρ : Fin (k + 1) → Equiv.Perm (Fin M)) t.succ * Equiv.swap x y) =
          Fin.cons (α := fun _ => Equiv.Perm (Fin M)) σ (Function.update ρ t (ρ t * Equiv.swap x y)) := by
        funext i; cases i using Fin.cases with
        | zero => simp [Function.update_of_ne (Fin.succ_ne_zero t).symm]
        | succ a =>
          by_cases hat : a = t
          · subst hat; simp
          · simp [Function.update_of_ne hat, Function.update_of_ne (Fin.succ_inj.ne.mpr hat)]
      rw [← hupd]
      exact hswap (Fin.cons σ ρ) t.succ x y
    calc meanUniv (fun π => Real.exp (s * F π))
        = meanUniv (fun σ : Equiv.Perm (Fin M) =>
            meanUniv (fun ρ : Fin k → Equiv.Perm (Fin M) => Real.exp (s * F (Fin.cons σ ρ)))) :=
          hsplit _
      _ ≤ meanUniv (fun σ : Equiv.Perm (Fin M) =>
            Real.exp (s ^ 2 * c ^ 2 * ((k : ℝ) * (M : ℝ)) / 2) * Real.exp (s * G σ)) :=
          meanUniv_mono hinner
      _ = Real.exp (s ^ 2 * c ^ 2 * ((k : ℝ) * (M : ℝ)) / 2) *
            meanUniv (fun σ : Equiv.Perm (Fin M) => Real.exp (s * G σ)) := meanUniv_const_mul _ _
      _ ≤ Real.exp (s ^ 2 * c ^ 2 * ((k : ℝ) * (M : ℝ)) / 2) *
            (Real.exp (s ^ 2 * c ^ 2 * (M : ℝ) / 2) * Real.exp (s * meanUniv G)) := by
          gcongr
          exact perm_mgf_single M G c s hc hG_lip
      _ = Real.exp (s ^ 2 * c ^ 2 * (((k + 1 : ℕ) : ℝ) * (M : ℝ)) / 2) *
            Real.exp (s * meanUniv F) := by
          rw [show meanUniv G = meanUniv F from (hsplit F).symm, ← mul_assoc, ← Real.exp_add]
          congr 2; push_cast; ring

/-- Azuma–Hoeffding upper-tail inequality on `j` independent uniform permutations of `Fin M`. -/
theorem azuma_perms (j M : ℕ) (F : (Fin j → Equiv.Perm (Fin M)) → ℝ)
    (c u : ℝ) (hc : 0 < c) (hu : 0 < u)
    (hswap : ∀ (π : Fin j → Equiv.Perm (Fin M)) (t : Fin j) (x y : Fin M),
      |F (Function.update π t (π t * Equiv.swap x y)) - F π| ≤ c) :
    open Classical in
    ((Finset.univ.filter fun π : Fin j → Equiv.Perm (Fin M) =>
      ((∑ ρ : Fin j → Equiv.Perm (Fin M), F ρ) /
        (Fintype.card (Fin j → Equiv.Perm (Fin M)) : ℝ)) + u ≤ F π).card : ℝ) /
      (Fintype.card (Fin j → Equiv.Perm (Fin M)) : ℝ) ≤
    Real.exp (-u ^ 2 / (2 * (j : ℝ) * (M : ℝ) * c ^ 2)) := by
  by_cases hzero : j = 0 ∨ M = 0
  · have hsub : Subsingleton (Fin j → Equiv.Perm (Fin M)) := by
      rcases hzero with rfl | rfl
      · infer_instance
      · infer_instance
    have hempty : (Finset.univ.filter fun π : Fin j → Equiv.Perm (Fin M) =>
        ((∑ ρ : Fin j → Equiv.Perm (Fin M), F ρ) /
          (Fintype.card (Fin j → Equiv.Perm (Fin M)) : ℝ)) + u ≤ F π) = ∅ := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_le]
      have huniq : Unique (Fin j → Equiv.Perm (Fin M)) := ⟨⟨π⟩, fun ρ => Subsingleton.elim ρ π⟩
      have hcard : Fintype.card (Fin j → Equiv.Perm (Fin M)) = 1 := @Fintype.card_unique _ huniq _
      have hsum : ∑ ρ : Fin j → Equiv.Perm (Fin M), F ρ = F π := by
        rw [Fintype.sum_eq_single π fun ρ hρ => absurd (Subsingleton.elim ρ π) hρ]
      rw [hcard, hsum]; simp; linarith
    rw [hempty]; simp; positivity
  push Not at hzero
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero.1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero.2)
  set μ : ℝ := meanUniv F
  set s : ℝ := u / ((j : ℝ) * (M : ℝ) * c ^ 2)
  have hs_pos : 0 < s := by positivity
  have hmarkov : ((Finset.univ.filter fun π : Fin j → Equiv.Perm (Fin M) => μ + u ≤ F π).card : ℝ) /
      (Fintype.card (Fin j → Equiv.Perm (Fin M)) : ℝ) * Real.exp (s * (μ + u)) ≤
      meanUniv (fun π => Real.exp (s * F π)) := by
    rw [meanUniv, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc ((Finset.univ.filter fun π : Fin j → Equiv.Perm (Fin M) => μ + u ≤ F π).card : ℝ) *
            Real.exp (s * (μ + u))
        = ∑ _π ∈ Finset.univ.filter (fun π : Fin j → Equiv.Perm (Fin M) => μ + u ≤ F π),
            Real.exp (s * (μ + u)) := by simp
      _ ≤ ∑ π ∈ Finset.univ.filter (fun π : Fin j → Equiv.Perm (Fin M) => μ + u ≤ F π),
            Real.exp (s * F π) :=
          Finset.sum_le_sum fun π hπ => Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hπ).2 hs_pos.le)
      _ ≤ ∑ π : Fin j → Equiv.Perm (Fin M), Real.exp (s * F π) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hmgf := perm_mgf_prod j M F c s hc hswap
  have hle : ((Finset.univ.filter fun π : Fin j → Equiv.Perm (Fin M) => μ + u ≤ F π).card : ℝ) /
      (Fintype.card (Fin j → Equiv.Perm (Fin M)) : ℝ) * Real.exp (s * (μ + u)) ≤
      Real.exp (s ^ 2 * c ^ 2 * ((j : ℝ) * (M : ℝ)) / 2) * Real.exp (s * μ) := hmarkov.trans hmgf
  rw [show s * (μ + u) = s * μ + s * u by ring, Real.exp_add] at hle
  have hle2 : ((Finset.univ.filter fun π : Fin j → Equiv.Perm (Fin M) => μ + u ≤ F π).card : ℝ) /
      (Fintype.card (Fin j → Equiv.Perm (Fin M)) : ℝ) * Real.exp (s * u) ≤
      Real.exp (s ^ 2 * c ^ 2 * ((j : ℝ) * (M : ℝ)) / 2) := by
    have hexp_pos : 0 < Real.exp (s * μ) := Real.exp_pos _
    nlinarith
  calc ((Finset.univ.filter fun π : Fin j → Equiv.Perm (Fin M) => μ + u ≤ F π).card : ℝ) /
        (Fintype.card (Fin j → Equiv.Perm (Fin M)) : ℝ)
      ≤ Real.exp (s ^ 2 * c ^ 2 * ((j : ℝ) * (M : ℝ)) / 2) / Real.exp (s * u) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr hle2
    _ = Real.exp (s ^ 2 * c ^ 2 * ((j : ℝ) * (M : ℝ)) / 2 - s * u) := (Real.exp_sub _ _).symm
    _ = Real.exp (-u ^ 2 / (2 * (j : ℝ) * (M : ℝ) * c ^ 2)) := by
        congr 1; simp only [s]; field_simp; ring

/-! ### Part 5: Configuration model, switching, and Theorem 2 (Section 3.4) -/

/-- Transitivity of `Equiv.Perm (Fin M)` on `m`-tuples of distinct elements (`Fin m ↪ Fin M`). -/
private lemma perm_transitive_embedding {M : ℕ} :
    ∀ {m : ℕ} (f g : Fin m ↪ Fin M), ∃ τ : Equiv.Perm (Fin M), ∀ a : Fin m, τ (f a) = g a := by
  intro m
  induction m with
  | zero => intro _ _; exact ⟨1, fun a => a.elim0⟩
  | succ k ih =>
    intro f g
    obtain ⟨τ, hτ⟩ := ih (Fin.castSuccEmb.trans f) (Fin.castSuccEmb.trans g)
    refine ⟨Equiv.swap (τ (f (Fin.last k))) (g (Fin.last k)) * τ, fun a => ?_⟩
    cases a using Fin.lastCases with
    | last => simp
    | cast i =>
      have hi : τ (f i.castSucc) = g i.castSucc := hτ i
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hi]
      have hne1 : g i.castSucc ≠ τ (f (Fin.last k)) := by
        rw [← hi]
        intro h
        exact Fin.castSucc_ne_last i (f.injective (τ.injective h))
      have hne2 : g i.castSucc ≠ g (Fin.last k) := fun h =>
        Fin.castSucc_ne_last i (g.injective h)
      exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

/-- Exact fiber size of evaluating a uniform permutation on a fixed injective `m`-tuple. -/
private lemma card_perm_fixing_emb {M m : ℕ} (f g : Fin m ↪ Fin M) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (f a) = g a).card *
      M.descFactorial m = Fintype.card (Equiv.Perm (Fin M)) := by
  have heq_fiber : ∀ h : Fin m ↪ Fin M,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (f a) = h a).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (f a) = g a).card := by
    intro h
    obtain ⟨τ, hτ⟩ := perm_transitive_embedding h g
    refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
    · intro σ hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
      simp [(Finset.mem_filter.mp hσ).2 a, hτ a]
    · intro σ₁ _ σ₂ _ heq; exact mul_left_cancel heq
    · intro σ hσ
      refine ⟨τ⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩, by simp⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, (Finset.mem_filter.mp hσ).2 a, ← hτ a]
      exact τ.symm_apply_apply _
  have hpart : ∑ h : Fin m ↪ Fin M,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (f a) = h a).card =
      Fintype.card (Equiv.Perm (Fin M)) := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion (fun h : Fin m ↪ Fin M =>
          Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (f a) = h a) =
          Finset.univ := by
        ext σ
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
        exact ⟨f.trans σ.toEmbedding, fun _ => rfl⟩
      rw [huniv, Finset.card_univ]
    · intro h₁ _ h₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro σ h1 h2
      exact hne (Function.Embedding.ext fun a =>
        ((Finset.mem_filter.mp h1).2 a).symm.trans ((Finset.mem_filter.mp h2).2 a))
  simp_rw [heq_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin] at hpart
  nlinarith

private lemma meanUniv_perm_eq_single {M : ℕ} (v s : Fin M) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => σ v = s).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin M)) : ℝ) = 1 / (M : ℝ) := by
  have hM : 0 < M := Fin.pos v
  have h := card_perm_fixing_emb
    ⟨fun _ : Fin 1 => v, fun _ _ _ => Subsingleton.elim _ _⟩
    ⟨fun _ : Fin 1 => s, fun _ _ _ => Subsingleton.elim _ _⟩
  simp only [Fin.forall_fin_one, Nat.descFactorial_one] at h
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin M)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hr : ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => σ v = s).card : ℝ) * (M : ℝ) =
      (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by exact_mod_cast h
  rw [div_eq_div_iff hcard_pos.ne' hM_pos.ne']; linarith

private lemma meanUniv_perm_eq_pair {M : ℕ} {v₀ v₁ s₀ s₁ : Fin M}
    (hv : v₀ ≠ v₁) (hs : s₀ ≠ s₁) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => σ v₀ = s₀ ∧ σ v₁ = s₁).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin M)) : ℝ) = 1 / ((M : ℝ) * ((M : ℝ) - 1)) := by
  have hM2 : 2 ≤ M := by
    have : 2 ≤ Fintype.card (Fin M) := by
      calc 2 = ({v₀, v₁} : Finset (Fin M)).card := (Finset.card_pair hv).symm
        _ ≤ Fintype.card (Fin M) := Finset.card_le_univ _
    simpa using this
  let fv : Fin 2 ↪ Fin M := ⟨fun i => if i = 0 then v₀ else v₁, by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  let fs : Fin 2 ↪ Fin M := ⟨fun i => if i = 0 then s₀ else s₁, by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  have h := card_perm_fixing_emb fv fs
  have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin 2, σ (fv a) = fs a) =
      Finset.univ.filter fun σ : Equiv.Perm (Fin M) => σ v₀ = s₀ ∧ σ v₁ = s₁ := by
    have hfv0 : fv 0 = v₀ := rfl
    have hfv1 : fv 1 = v₁ := rfl
    have hfs0 : fs 0 = s₀ := rfl
    have hfs1 : fs 1 = s₁ := rfl
    ext σ; rw [Finset.mem_filter, Finset.mem_filter, Fin.forall_fin_two, hfv0, hfv1, hfs0, hfs1]
  rw [hfilt, Nat.descFactorial_succ, Nat.descFactorial_one] at h
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin M)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hden : (0 : ℝ) < (M : ℝ) * ((M : ℝ) - 1) := by nlinarith
  have hr : ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => σ v₀ = s₀ ∧ σ v₁ = s₁).card : ℝ) *
      (((M : ℝ) - 1) * (M : ℝ)) = (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) h
    push_cast [Nat.cast_sub (show 1 ≤ M by omega)] at this
    linarith
  rw [div_eq_div_iff hcard_pos.ne' hden.ne']; linarith

private lemma descFactorial_ge_pow_half {M m : ℕ} (hm : 2 * m ≤ M) :
    ((M : ℝ) / 2) ^ m ≤ (M.descFactorial m : ℝ) := by
  have h1 : (M - m) ^ m ≤ M.descFactorial m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) k).trans (ih (by omega)))
  have h2 : (M : ℝ) / 2 ≤ ((M - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
    linarith
  calc ((M : ℝ) / 2) ^ m ≤ ((M - m : ℕ) : ℝ) ^ m := pow_le_pow_left₀ (by positivity) h2 m
    _ = (((M - m) ^ m : ℕ) : ℝ) := (Nat.cast_pow _ _).symm
    _ ≤ (M.descFactorial m : ℝ) := Nat.cast_le.mpr h1

private lemma card_div_eq_fin {a b : ℕ} (hb : 1 ≤ b) (x : Fin a) :
    (Finset.univ.filter fun s : Fin (b * a) => s.val / b = x.val).card = b := by
  have heq : (Finset.univ.filter fun s : Fin (b * a) => s.val / b = x.val) =
      Finset.univ.image fun t : Fin b =>
        (⟨b * x.val + t.val, by nlinarith [x.isLt, t.isLt]⟩ : Fin (b * a)) := by
    ext ⟨s, hs⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.mk.injEq]
    constructor
    · intro hdiv
      refine ⟨⟨s % b, Nat.mod_lt s hb⟩, ?_⟩
      have := Nat.div_add_mod s b
      rw [hdiv] at this; exact this
    · rintro ⟨⟨t, ht⟩, rfl⟩
      rw [Nat.mul_add_div hb, Nat.div_eq_of_lt ht, add_zero]
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro t₁ t₂ h
    ext
    have := congrArg Fin.val h
    dsimp at this; omega

/-- Outer vertices of a configuration-model graph: `P = Fin r × Fin (r * q)` and
    `W = Fin J × Fin (B * q)`. -/
private abbrev CfgOuter (r J q B : ℕ) := (Fin r × Fin (r * q)) ⊕ (Fin J × Fin (B * q))

/-- Middle and outer vertices of a configuration-model graph (`M = r * B * q`). -/
private abbrev CfgVert (r J q B : ℕ) := Fin (r * B * q) ⊕ CfgOuter r J q B

/-- Group index of an outer layer part (`Fin r` for `P_i`, `Fin J` for `W_j`). -/
private abbrev CfgGrp (r J : ℕ) := Fin r ⊕ Fin J

/-- Slot configuration: one permutation of `Fin (r * B * q)` per outer group. -/
private abbrev CfgPerm (r J q B : ℕ) := CfgGrp r J → Equiv.Perm (Fin (r * B * q))

private def cfgPOwner {r q B : ℕ} (s : Fin (r * B * q)) : Fin (r * q) :=
  ⟨s.val / B, by
    by_cases hB : B = 0
    · exfalso; subst hB; simp at s; exact s.elim0
    · rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hB)]
      nlinarith [s.isLt]⟩

private def cfgWOwner {r q B : ℕ} (s : Fin (r * B * q)) : Fin (B * q) :=
  ⟨s.val / r, by
    by_cases hr : r = 0
    · exfalso; subst hr; simp at s; exact s.elim0
    · rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hr)]
      nlinarith [s.isLt]⟩

private def cfgGroupNbr {r J q B : ℕ} (π : CfgPerm r J q B) :
    CfgGrp r J → Fin (r * B * q) → CfgOuter r J q B
  | Sum.inl i, v => Sum.inl (i, cfgPOwner (π (Sum.inl i) v))
  | Sum.inr j, v => Sum.inr (j, cfgWOwner (π (Sum.inr j) v))

private def cfgAdjRel {r J q B : ℕ} (π : CfgPerm r J q B) :
    Fin (r * B * q) → CfgOuter r J q B → Prop
  | v, Sum.inl (i, x) => cfgPOwner (π (Sum.inl i) v) = x
  | v, Sum.inr (j, y) => cfgWOwner (π (Sum.inr j) v) = y

private def cfgOuterGrp {r J q B : ℕ} : CfgOuter r J q B → CfgGrp r J
  | Sum.inl (i, _) => Sum.inl i
  | Sum.inr (j, _) => Sum.inr j

private lemma cfgAdjRel_iff_groupNbr {r J q B : ℕ} (π : CfgPerm r J q B)
    (v : Fin (r * B * q)) (u : CfgOuter r J q B) :
    cfgAdjRel π v u ↔ cfgGroupNbr π (cfgOuterGrp u) v = u := by
  rcases u with ⟨i, x⟩ | ⟨j, y⟩ <;> simp [cfgAdjRel, cfgGroupNbr, cfgOuterGrp]

private def cfgGraph {r J q B : ℕ} (π : CfgPerm r J q B) : SimpleGraph (CfgVert r J q B) where
  Adj
    | Sum.inl v, Sum.inr u => cfgAdjRel π v u
    | Sum.inr u, Sum.inl v => cfgAdjRel π v u
    | _, _ => False
  symm := ⟨by rintro (v | u) (v' | u') h <;> exact h⟩
  loopless := ⟨by rintro (v | u) h <;> exact h⟩

private def cfgLayered {r J q B : ℕ} (π : CfgPerm r J q B) : LayeredGraph 2 where
  sz
    | ⟨0, _⟩ => r * (r * q)
    | ⟨1, _⟩ => r * B * q
    | ⟨2, _⟩ => J * (B * q)
  parents
    | ⟨0, _⟩ => fun v => Finset.univ.image fun i : Fin r =>
        finProdFinEquiv (i, cfgPOwner (π (Sum.inl i) v))
    | ⟨1, _⟩ => fun w =>
        Finset.univ.filter fun v : Fin (r * B * q) =>
          cfgWOwner (π (Sum.inr (finProdFinEquiv.symm w).1) v) = (finProdFinEquiv.symm w).2

private def cfgVertEquiv {r J q B : ℕ} (π : CfgPerm r J q B) :
    CfgVert r J q B ≃ (cfgLayered π).Vert where
  toFun
    | Sum.inl v => ⟨1, v⟩
    | Sum.inr (Sum.inl p) => ⟨0, finProdFinEquiv p⟩
    | Sum.inr (Sum.inr w) => ⟨2, finProdFinEquiv w⟩
  invFun
    | ⟨⟨0, _⟩, x⟩ => Sum.inr (Sum.inl (finProdFinEquiv.symm x))
    | ⟨⟨1, _⟩, v⟩ => Sum.inl v
    | ⟨⟨2, _⟩, w⟩ => Sum.inr (Sum.inr (finProdFinEquiv.symm w))
  left_inv := by rintro (v | (p | w)) <;> simp
  right_inv := by
    rintro ⟨⟨i, hi⟩, x⟩
    match i, hi with
    | 0, _ => exact Sigma.ext rfl (heq_of_eq (finProdFinEquiv.apply_symm_apply x))
    | 1, _ => rfl
    | 2, _ => exact Sigma.ext rfl (heq_of_eq (finProdFinEquiv.apply_symm_apply x))

private def cfgIso {r J q B : ℕ} (π : CfgPerm r J q B) :
    cfgGraph π ≃g (cfgLayered π).toSimpleGraph where
  toEquiv := cfgVertEquiv π
  map_rel_iff' := by
    have hp : ∀ (v : Fin (r * B * q)) (i : Fin r) (x : Fin (r * q)),
        (cfgLayered π).Adj ⟨0, finProdFinEquiv (i, x)⟩ ⟨1, v⟩ ↔ cfgPOwner (π (Sum.inl i) v) = x := by
      intro v i x
      simp only [LayeredGraph.Adj]
      constructor
      · rintro (⟨k, hi, _, hmem⟩ | ⟨_, hi, _, _⟩)
        · have hk0 : k = 0 := Fin.ext (by have := congrArg Fin.val hi; simpa using this.symm)
          subst hk0
          change finProdFinEquiv (i, x) ∈ Finset.univ.image
            (fun i' : Fin r => finProdFinEquiv (i', cfgPOwner (π (Sum.inl i') v))) at hmem
          rcases Finset.mem_image.mp hmem with ⟨i', _, hi'⟩
          have heq := Prod.mk.inj (finProdFinEquiv.injective hi')
          rw [← heq.1]; exact heq.2
        · have := congrArg Fin.val hi; simp at this
      · intro h
        refine Or.inl ⟨0, rfl, rfl, ?_⟩
        change finProdFinEquiv (i, x) ∈ Finset.univ.image
          (fun i' : Fin r => finProdFinEquiv (i', cfgPOwner (π (Sum.inl i') v)))
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by rw [h]⟩
    have hw : ∀ (v : Fin (r * B * q)) (j : Fin J) (y : Fin (B * q)),
        (cfgLayered π).Adj ⟨1, v⟩ ⟨2, finProdFinEquiv (j, y)⟩ ↔ cfgWOwner (π (Sum.inr j) v) = y := by
      intro v j y
      simp only [LayeredGraph.Adj]
      constructor
      · rintro (⟨k, hi, _, hmem⟩ | ⟨_, _, hj, _⟩)
        · have hk1 : k = 1 := Fin.ext (by have := congrArg Fin.val hi; simpa using this.symm)
          subst hk1
          change v ∈ Finset.univ.filter (fun v : Fin (r * B * q) =>
            cfgWOwner (π (Sum.inr (finProdFinEquiv.symm (finProdFinEquiv (j, y))).1) v) =
              (finProdFinEquiv.symm (finProdFinEquiv (j, y))).2) at hmem
          simpa using (Finset.mem_filter.mp hmem).2
        · have := congrArg Fin.val hj; simp at this; omega
      · intro h
        refine Or.inl ⟨1, rfl, rfl, ?_⟩
        change v ∈ Finset.univ.filter (fun v : Fin (r * B * q) =>
          cfgWOwner (π (Sum.inr (finProdFinEquiv.symm (finProdFinEquiv (j, y))).1) v) =
            (finProdFinEquiv.symm (finProdFinEquiv (j, y))).2)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h⟩
    have hno : ∀ (a b : (cfgLayered π).Vert),
        a.1.val + 1 ≠ b.1.val → b.1.val + 1 ≠ a.1.val → ¬ (cfgLayered π).Adj a b := by
      rintro ⟨i, _⟩ ⟨j, _⟩ h1 h2 (⟨k, hi, hj, _⟩ | ⟨k, hi, hj, _⟩) <;>
        · have := congrArg Fin.val hi; have := congrArg Fin.val hj
          simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
    intro a b
    rcases a with v | (⟨i, x⟩ | ⟨j, y⟩) <;> rcases b with v' | (⟨i', x'⟩ | ⟨j', y'⟩)
    · exact iff_of_false (hno ⟨1, v⟩ ⟨1, v'⟩ (by dsimp; omega) (by dsimp; omega)) id
    · exact ((cfgLayered π).toSimpleGraph.adj_comm _ _).trans (hp v i' x')
    · exact hw v j' y'
    · exact hp v' i x
    · exact iff_of_false (hno ⟨0, _⟩ ⟨0, _⟩ (by dsimp; omega) (by dsimp; omega)) id
    · exact iff_of_false (hno ⟨0, _⟩ ⟨2, _⟩ (by dsimp; omega) (by dsimp; omega)) id
    · exact ((cfgLayered π).toSimpleGraph.adj_comm _ _).trans (hw v' j y)
    · exact iff_of_false (hno ⟨2, _⟩ ⟨0, _⟩ (by dsimp; omega) (by dsimp; omega)) id
    · exact iff_of_false (hno ⟨2, _⟩ ⟨2, _⟩ (by dsimp; omega) (by dsimp; omega)) id

private lemma cfg_card_pNbrs {r J q B : ℕ} (hB : 1 ≤ B) (π : CfgPerm r J q B)
    (i : Fin r) (x : Fin (r * q)) :
    (Finset.univ.filter fun v : Fin (r * B * q) => cfgPOwner (π (Sum.inl i) v) = x).card = B := by
  have heq : (Finset.univ.filter fun v : Fin (r * B * q) => cfgPOwner (π (Sum.inl i) v) = x).card =
      (Finset.univ.filter fun s : Fin (B * (r * q)) => s.val / B = x.val).card := by
    let e : Fin (r * B * q) ≃ Fin (B * (r * q)) := finCongr (by ring)
    refine Finset.card_bij (fun v _ => e (π (Sum.inl i) v)) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [e, cfgPOwner, Fin.ext_iff] using (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact (π (Sum.inl i)).injective (e.injective h)
    · intro s hs
      refine ⟨(π (Sum.inl i))⁻¹ (e.symm s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      ext; simpa [e, cfgPOwner] using (Finset.mem_filter.mp hs).2
  rw [heq, card_div_eq_fin hB x]

private lemma cfg_card_wNbrs {r J q B : ℕ} (hr : 1 ≤ r) (π : CfgPerm r J q B)
    (j : Fin J) (y : Fin (B * q)) :
    (Finset.univ.filter fun v : Fin (r * B * q) => cfgWOwner (π (Sum.inr j) v) = y).card = r := by
  have heq : (Finset.univ.filter fun v : Fin (r * B * q) => cfgWOwner (π (Sum.inr j) v) = y).card =
      (Finset.univ.filter fun s : Fin (r * (B * q)) => s.val / r = y.val).card := by
    let e : Fin (r * B * q) ≃ Fin (r * (B * q)) := finCongr (by ring)
    refine Finset.card_bij (fun v _ => e (π (Sum.inr j) v)) ?_ ?_ ?_
    · intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [e, cfgWOwner, Fin.ext_iff] using (Finset.mem_filter.mp hv).2
    · intro v₁ _ v₂ _ h; exact (π (Sum.inr j)).injective (e.injective h)
    · intro s hs
      refine ⟨(π (Sum.inr j))⁻¹ (e.symm s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      ext; simpa [e, cfgWOwner] using (Finset.mem_filter.mp hs).2
  rw [heq, card_div_eq_fin hr y]

private lemma cfg_deg_v {r J q B : ℕ} (π : CfgPerm r J q B) (v : Fin (r * B * q)) :
    ((cfgGraph π).neighborSet (Sum.inl v)).ncard = r + J := by
  have hs : (cfgGraph π).neighborSet (Sum.inl v) =
      ↑(Finset.univ.image fun g : CfgGrp r J => (Sum.inr (cfgGroupNbr π g v) : CfgVert r J q B)) := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
    rcases x with v' | (⟨i, x⟩ | ⟨j, y⟩)
    · simp [cfgGraph]
    · simp only [cfgGraph, cfgAdjRel, Sum.inr.injEq]
      constructor
      · intro h; exact ⟨Sum.inl i, by simp [cfgGroupNbr, h]⟩
      · rintro ⟨g | g, hg⟩
        · simp only [cfgGroupNbr, Sum.inl.injEq, Prod.mk.injEq] at hg; rw [← hg.1]; exact hg.2
        · simp [cfgGroupNbr] at hg
    · simp only [cfgGraph, cfgAdjRel, Sum.inr.injEq]
      constructor
      · intro h; exact ⟨Sum.inr j, by simp [cfgGroupNbr, h]⟩
      · rintro ⟨g | g, hg⟩
        · simp [cfgGroupNbr] at hg
        · simp only [cfgGroupNbr, Sum.inr.injEq, Prod.mk.injEq] at hg; rw [← hg.1]; exact hg.2
  rw [hs, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · simp
  · rintro (i₁ | j₁) (i₂ | j₂) h <;> simp [cfgGroupNbr] at h <;> simp [h]

private lemma cfg_deg_p {r J q B : ℕ} (hB : 1 ≤ B) (π : CfgPerm r J q B)
    (i : Fin r) (x : Fin (r * q)) :
    ((cfgGraph π).neighborSet (Sum.inr (Sum.inl (i, x)))).ncard = B := by
  have hs : (cfgGraph π).neighborSet (Sum.inr (Sum.inl (i, x))) =
      ↑((Finset.univ.filter fun v : Fin (r * B * q) => cfgPOwner (π (Sum.inl i) v) = x).image
        (Sum.inl : Fin (r * B * q) → CfgVert r J q B)) := by
    ext y
    rcases y with v | u <;> simp [cfgGraph, cfgAdjRel]
  rw [hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ Sum.inl_injective,
    cfg_card_pNbrs hB π i x]

private lemma cfg_deg_w {r J q B : ℕ} (hr : 1 ≤ r) (π : CfgPerm r J q B)
    (j : Fin J) (y : Fin (B * q)) :
    ((cfgGraph π).neighborSet (Sum.inr (Sum.inr (j, y)))).ncard = r := by
  have hs : (cfgGraph π).neighborSet (Sum.inr (Sum.inr (j, y))) =
      ↑((Finset.univ.filter fun v : Fin (r * B * q) => cfgWOwner (π (Sum.inr j) v) = y).image
        (Sum.inl : Fin (r * B * q) → CfgVert r J q B)) := by
    ext z
    rcases z with v | u <;> simp [cfgGraph, cfgAdjRel]
  rw [hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ Sum.inl_injective,
    cfg_card_wNbrs hr π j y]

private lemma cfg_maxDegLe {r J q B : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B) (π : CfgPerm r J q B) :
    MaxDegLe (cfgGraph π) (max B (r + J)) := by
  rintro (v | (⟨i, x⟩ | ⟨j, y⟩))
  · rw [cfg_deg_v]; exact le_max_right _ _
  · rw [cfg_deg_p hB]; exact le_max_left _ _
  · rw [cfg_deg_w hr]; omega

private lemma cfg_isDegenerate {d r : ℕ} (H : LayeredGraph d) (hH : H.InClass r) :
    IsDegenerate H.toSimpleGraph r := by
  intro S hS
  obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S (fun u : H.Vert => u.1.val) hS
  refine ⟨v, hvS, ?_⟩
  rcases v with ⟨i, x⟩
  by_cases hi0 : i.val = 0
  · have hemp : H.toSimpleGraph.neighborSet ⟨i, x⟩ ∩ (S : Set H.Vert) = ∅ := by
      ext ⟨j, y⟩
      simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hadj hyS
      have hle := hvmax ⟨j, y⟩ hyS
      rcases hadj with ⟨k, hi, hj, _⟩ | ⟨k, hi, _, _⟩
      · have := congrArg Fin.val hi; have := congrArg Fin.val hj; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
      · have := congrArg Fin.val hi; simp only [Fin.val_succ] at this; omega
    simp [hemp]
  · let k : Fin d := ⟨i.val - 1, by omega⟩
    have hik : i = k.succ := Fin.ext (by simp [k]; omega)
    have hsub : H.toSimpleGraph.neighborSet ⟨i, x⟩ ∩ (S : Set H.Vert) ⊆
        ↑((H.parents k (cast (congrArg (fun t => Fin (H.sz t)) hik) x)).image
          fun y : Fin (H.sz k.castSucc) => (⟨k.castSucc, y⟩ : H.Vert)) := by
      rintro ⟨j, y⟩ ⟨hadj, hyS⟩
      have hle := hvmax ⟨j, y⟩ hyS
      simp only [Finset.mem_coe, Finset.mem_image]
      rcases hadj with ⟨k', hi, hj, _⟩ | ⟨k', hi, hj, hmem⟩
      · have := congrArg Fin.val hi; have := congrArg Fin.val hj; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
      · have hkk' : k' = k := Fin.ext (by have := congrArg Fin.val hi; simp [k] at *; omega)
        subst hkk'
        refine ⟨cast (congrArg (fun t => Fin (H.sz t)) hj) y, hmem, ?_⟩
        cases hj; rfl
    calc (H.toSimpleGraph.neighborSet ⟨i, x⟩ ∩ (S : Set H.Vert)).ncard
        ≤ _ := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = _ := Set.ncard_coe_finset _
      _ ≤ (H.parents k _).card := Finset.card_image_le
      _ ≤ r := hH k _

/-- Promote a configuration with `GirthAtLeast _ 6` to `StructureL_r r` with identical layered graph. -/
private def cfgToStructure {r J q B : ℕ} (π : CfgPerm r J q B)
    (hgirth : GirthAtLeast (cfgGraph π) 6) : StructureL_r r where
  l := r * q
  M := r * B * q
  Wsz := J * (B * q)
  parentOf v i := cfgPOwner (π (Sum.inl i) v)
  wNbrs w := Finset.univ.filter fun v : Fin (r * B * q) =>
    cfgWOwner (π (Sum.inr (finProdFinEquiv.symm w).1) v) = (finProdFinEquiv.symm w).2
  wNbrs_card w := by
    by_cases hr : r = 0
    · subst hr; exact (finProdFinEquiv.symm w).2 |> fun _ => by simp
    · exact (cfg_card_wNbrs (Nat.pos_of_ne_zero hr) π _ _).le
  wNbrs_disj := by
    intro w v₁ hv₁ v₂ hv₂ hne i hp
    set x := cfgPOwner (π (Sum.inl i) v₁)
    set w' := finProdFinEquiv.symm w
    have h1 : (cfgGraph π).Adj (Sum.inl v₁) (Sum.inr (Sum.inl (i, x))) := rfl
    have h2 : (cfgGraph π).Adj (Sum.inr (Sum.inl (i, x))) (Sum.inl v₂) := hp.symm
    have h3 : (cfgGraph π).Adj (Sum.inl v₂) (Sum.inr (Sum.inr w')) := (Finset.mem_filter.mp hv₂).2
    have h4 : (cfgGraph π).Adj (Sum.inr (Sum.inr w')) (Sum.inl v₁) := (Finset.mem_filter.mp hv₁).2
    let p : (cfgGraph π).Walk (Sum.inl v₁) (Sum.inl v₁) :=
      .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
    have hcyc : p.IsCycle := by
      refine ⟨⟨by simp [p, SimpleGraph.Walk.isTrail_def, hne, hne.symm], by simp [p]⟩,
        by simp [p, hne.symm]⟩
    have h6 := hgirth p hcyc
    simp [p] at h6

private lemma cfg_ball_card_le {V : Type*} [Fintype V] (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : MaxDegLe G Δ) (x : V) (n : ℕ) :
    (Finset.univ.filter fun y : V => ∃ p : G.Walk x y, p.length ≤ n).card ≤ (Δ + 1) ^ n := by
  induction n with
  | zero =>
    have hsub : (Finset.univ.filter fun y : V => ∃ p : G.Walk x y, p.length ≤ 0) ⊆ {x} := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨p, hp⟩
      have h0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
      exact Finset.mem_singleton.mpr (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
    simpa using Finset.card_le_card hsub
  | succ m ih =>
    let Bm := Finset.univ.filter fun y : V => ∃ p : G.Walk x y, p.length ≤ m
    have hsub : (Finset.univ.filter fun y : V => ∃ p : G.Walk x y, p.length ≤ m + 1) ⊆
        Bm.biUnion fun z => insert z (Finset.univ.filter fun y : V => G.Adj z y) := by
      intro y hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨p, hp⟩
      cases hr : p.reverse with
      | nil =>
        exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .nil, Nat.zero_le _⟩,
          Finset.mem_insert_self _ _⟩
      | @cons _ z _ h q =>
        refine Finset.mem_biUnion.mpr ⟨z, ?_, Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.reverse, ?_⟩
        have hlen := congrArg SimpleGraph.Walk.length hr
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen ⊢
        omega
    calc _ ≤ ∑ z ∈ Bm, (insert z (Finset.univ.filter fun y : V => G.Adj z y)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Bm, (Δ + 1) := by
          refine Finset.sum_le_sum fun z _ => ?_
          have hdeg : (Finset.univ.filter fun y : V => G.Adj z y).card ≤ Δ := by
            have := hΔ z
            rwa [show G.neighborSet z = ↑(Finset.univ.filter fun y : V => G.Adj z y) by
              ext y; simp, Set.ncard_coe_finset] at this
          exact (Finset.card_insert_le _ _).trans (by omega)
      _ = Bm.card * (Δ + 1) := by simp
      _ ≤ (Δ + 1) ^ m * (Δ + 1) := Nat.mul_le_mul_right _ ih
      _ = (Δ + 1) ^ (m + 1) := (pow_succ _ _).symm

/-- Active short-cycle tuple of length `2 * t.val` (`2 ≤ t.val`, `2 * t.val < d`). -/
private abbrev SCTuple (r J q B d : ℕ) :=
  Σ t : Fin d, (Fin t.val → Fin (r * B * q)) × (Fin t.val → CfgOuter r J q B)

private lemma add_mod_inj {n k a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (k + a) % n = (k + b) % n) : a = b := by
  have hk : (k % n + a) % n = (k % n + b) % n := by simpa [Nat.mod_add_mod] using h
  have hkm : k % n < n := Nat.mod_lt k (by omega)
  have hwrap : ∀ m : ℕ, n ≤ m → m < 2 * n → m % n = m - n := fun m h1 h2 =>
    calc m % n = ((m - n) + n) % n := by congr 1; omega
      _ = (m - n) % n := Nat.add_mod_right _ _
      _ = m - n := Nat.mod_eq_of_lt (by omega)
  by_cases h1 : k % n + a < n <;> by_cases h2 : k % n + b < n
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hk; omega
  · rw [Nat.mod_eq_of_lt h1, hwrap (k % n + b) (by omega) (by omega)] at hk; omega
  · rw [hwrap (k % n + a) (by omega) (by omega), Nat.mod_eq_of_lt h2] at hk; omega
  · rw [hwrap (k % n + a) (by omega) (by omega), hwrap (k % n + b) (by omega) (by omega)] at hk; omega

private lemma sub_mod_inj {n k a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (k + n - a) % n = (k + n - b) % n) : a = b := by
  have h' : (k + (n - 1 - a)) % n = (k + (n - 1 - b)) % n := by
    have : ∀ x, x < n → k + n - x = k + (n - 1 - x) + 1 := fun x hx => by omega
    rw [this a ha, this b hb] at h
    have h1 : (k + (n - 1 - a) + 1) % n = ((k + (n - 1 - a)) % n + 1) % n := by rw [Nat.mod_add_mod]
    have h2 : (k + (n - 1 - b) + 1) % n = ((k + (n - 1 - b)) % n + 1) % n := by rw [Nat.mod_add_mod]
    rw [h1, h2] at h
    set xa := (k + (n - 1 - a)) % n
    set xb := (k + (n - 1 - b)) % n
    have := Nat.mod_lt (k + (n - 1 - a)) (by omega : 0 < n)
    have := Nat.mod_lt (k + (n - 1 - b)) (by omega : 0 < n)
    by_cases ca : xa + 1 = n <;> by_cases cb : xb + 1 = n
    · omega
    · rw [ca, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [cb, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
  have := add_mod_inj (n := n) (k := k) (by omega) (by omega) h'
  omega

private def finNext {t : ℕ} (ht : 0 < t) (i : Fin t) : Fin t :=
  ⟨(i.val + 1) % t, Nat.mod_lt _ ht⟩

private def IsActiveSC {r J q B d : ℕ} (π : CfgPerm r J q B) (c : SCTuple r J q B d) : Prop :=
  2 ≤ c.1.val ∧ 2 * c.1.val < d ∧
  Function.Injective c.2.1 ∧ Function.Injective c.2.2 ∧
  ∀ i : Fin c.1.val,
    cfgAdjRel π (c.2.1 i) (c.2.2 i) ∧
    cfgAdjRel π (c.2.1 (finNext (Fin.pos i) i)) (c.2.2 i)

private noncomputable def scCount {r J q B d : ℕ} (π : CfgPerm r J q B) : ℕ :=
  (Finset.univ.filter fun c : SCTuple r J q B d => IsActiveSC π c).card

private lemma isActiveSC_of_inj_cycle {r J q B d t : ℕ} (π : CfgPerm r J q B)
    (ht2 : 2 ≤ t) (htd : 2 * t < d)
    (w : Fin (2 * t) → CfgVert r J q B) (hinj : Function.Injective w)
    (hadj : ∀ k : Fin (2 * t), (cfgGraph π).Adj (w k) (w (finNext (by omega) k))) :
    ∃ c : SCTuple r J q B d, IsActiveSC π c ∧
      ∀ k : Fin (2 * t), ∀ v : Fin (r * B * q), w k = Sum.inl v → ∃ i, c.2.1 i = v := by
  have h2t : 0 < 2 * t := by omega
  have build : ∀ w' : Fin (2 * t) → CfgVert r J q B, Function.Injective w' →
      (∀ k : Fin (2 * t), (cfgGraph π).Adj (w' k) (w' (finNext h2t k))) →
      (w' ⟨0, h2t⟩).isLeft = true →
      ∃ c : SCTuple r J q B d, IsActiveSC π c ∧
        ∀ k : Fin (2 * t), ∀ v : Fin (r * B * q), w' k = Sum.inl v → ∃ i, c.2.1 i = v := by
    intro w' hw'_inj hw'_adj hw'0
    have hpar : ∀ k : ℕ, (hk : k < 2 * t) → (w' ⟨k, hk⟩).isLeft = decide (k % 2 = 0) := by
      intro k
      induction k with
      | zero => intro _; simpa using hw'0
      | succ n ih =>
        intro hn
        have had := hw'_adj ⟨n, by omega⟩
        have hnxt : finNext h2t ⟨n, by omega⟩ = ⟨n + 1, hn⟩ := Fin.ext (by
          simp [finNext, Nat.mod_eq_of_lt hn])
        rw [hnxt] at had
        have ihn := ih (by omega)
        cases h1 : w' ⟨n, by omega⟩ <;> cases h2 : w' ⟨n + 1, hn⟩ <;>
          simp [h1, h2, cfgGraph] at had ihn ⊢ <;> omega
    have hv_ex : ∀ i : Fin t, ∃ v : Fin (r * B * q), w' ⟨2 * i.val, by omega⟩ = Sum.inl v := by
      intro i
      have h := hpar (2 * i.val) (by omega)
      cases hw : w' ⟨2 * i.val, by omega⟩ <;> simp [hw] at h ⊢
    have hu_ex : ∀ i : Fin t, ∃ u : CfgOuter r J q B, w' ⟨2 * i.val + 1, by omega⟩ = Sum.inr u := by
      intro i
      have h := hpar (2 * i.val + 1) (by omega)
      cases hw : w' ⟨2 * i.val + 1, by omega⟩ <;> simp [hw] at h ⊢
    let vs : Fin t → Fin (r * B * q) := fun i => Classical.choose (hv_ex i)
    let us : Fin t → CfgOuter r J q B := fun i => Classical.choose (hu_ex i)
    refine ⟨⟨⟨t, by omega⟩, vs, us⟩, ⟨ht2, htd, ?_, ?_, ?_⟩, ?_⟩
    · intro i₁ i₂ heq
      have h := hw'_inj ((Classical.choose_spec (hv_ex i₁)).trans
        ((congrArg Sum.inl heq).trans (Classical.choose_spec (hv_ex i₂)).symm))
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro i₁ i₂ heq
      have h := hw'_inj ((Classical.choose_spec (hu_ex i₁)).trans
        ((congrArg Sum.inr heq).trans (Classical.choose_spec (hu_ex i₂)).symm))
      exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro i
      have hi_lt : i.val < t := i.isLt
      constructor
      · have h := hw'_adj ⟨2 * i.val, by omega⟩
        have hnxt : finNext h2t ⟨2 * i.val, by omega⟩ = ⟨2 * i.val + 1, by omega⟩ := Fin.ext (by
          simp [finNext, Nat.mod_eq_of_lt (show 2 * i.val + 1 < 2 * t by omega)])
        rw [hnxt, Classical.choose_spec (hv_ex i), Classical.choose_spec (hu_ex i)] at h
        exact h
      · have h := hw'_adj ⟨2 * i.val + 1, by omega⟩
        have ht0 : 0 < t := by omega
        have hnxt : finNext h2t ⟨2 * i.val + 1, by omega⟩ =
            ⟨2 * (finNext ht0 i).val, by have := (finNext ht0 i).isLt; omega⟩ := by
          ext; simp only [finNext]
          by_cases hlast : i.val + 1 = t
          · rw [hlast, show 2 * i.val + 1 + 1 = 2 * t by omega, Nat.mod_self, Nat.mod_self]
          · have hlt : i.val + 1 < t := by omega
            rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; ring
        rw [hnxt, Classical.choose_spec (hu_ex i), Classical.choose_spec (hv_ex _)] at h
        exact h
    · intro k v hwk
      have hp := hpar k.val k.isLt
      rw [hwk] at hp
      have hev : k.val % 2 = 0 := by simpa using hp.symm
      have hk_div : k.val / 2 < t := by omega
      refine ⟨⟨k.val / 2, hk_div⟩, ?_⟩
      have hspec := Classical.choose_spec (hv_ex ⟨k.val / 2, hk_div⟩)
      have hkeq : (⟨2 * (k.val / 2), by omega⟩ : Fin (2 * t)) = k := Fin.ext (by dsimp; omega)
      have hspec' := (congrArg w' hkeq).symm.trans hspec
      rw [hwk] at hspec'
      exact (Sum.inl.inj hspec').symm
  cases h0 : w ⟨0, h2t⟩ with
  | inl v => exact build w hinj hadj (by simp [h0])
  | inr u =>
    have h1 := hadj ⟨0, h2t⟩
    have h1is : (w (finNext h2t ⟨0, h2t⟩)).isLeft = true := by
      cases hw1 : w (finNext h2t ⟨0, h2t⟩) <;> simp [h0, hw1, cfgGraph] at h1 ⊢
    let w' : Fin (2 * t) → CfgVert r J q B := fun k => w (finNext h2t k)
    have hf_inj : Function.Injective (finNext h2t) := by
      intro a b hab
      have hval := congrArg Fin.val hab
      simp only [finNext] at hval
      ext
      by_cases ha : a.val + 1 = 2 * t <;> by_cases hb : b.val + 1 = 2 * t
      · omega
      · rw [ha, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [hb, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
    obtain ⟨c, hc, hmem⟩ := build w' (hinj.comp hf_inj) (fun k => hadj (finNext h2t k)) h1is
    refine ⟨c, hc, fun k v hwk => ?_⟩
    have hpre : ∃ k' : Fin (2 * t), finNext h2t k' = k := by
      by_cases hk0 : k.val = 0
      · exact ⟨⟨2 * t - 1, by omega⟩, Fin.ext (by simp [finNext, show 2 * t - 1 + 1 = 2 * t by omega, hk0])⟩
      · exact ⟨⟨k.val - 1, by omega⟩, Fin.ext (by
          simp [finNext, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt])⟩
    rcases hpre with ⟨k', hk'⟩
    exact hmem k' v (by simp [w', hk', hwk])

private lemma girth_of_no_activeSC {r J q B d : ℕ} (π : CfgPerm r J q B)
    (h0 : ∀ c : SCTuple r J q B d, ¬ IsActiveSC π c) :
    GirthAtLeast (cfgGraph π) d := by
  intro x p hp
  by_contra hlt
  push Not at hlt
  have h3 : 3 ≤ p.length := hp.three_le_length
  have hbip : ∀ {a b : CfgVert r J q B} (q : (cfgGraph π).Walk a b),
      (a.isLeft ≠ b.isLeft) ↔ q.length % 2 = 1 := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a c b had _ ih =>
      simp only [SimpleGraph.Walk.length_cons]
      have hac : a.isLeft ≠ c.isLeft := by cases a <;> cases c <;> simp [cfgGraph] at had ⊢
      cases ha : a.isLeft <;> cases hc : c.isLeft <;> cases hb : b.isLeft <;>
        simp_all <;> omega
  have hev : p.length % 2 = 0 := by
    have := (hbip p).not.mp (by simp)
    omega
  let t := p.length / 2
  have hlen : p.length = 2 * t := by omega
  have ht2 : 2 ≤ t := by omega
  have htd : 2 * t < d := by omega
  have h2t : 0 < 2 * t := by omega
  let w : Fin (2 * t) → CfgVert r J q B := fun k => p.getVert (k.val + 1)
  have hnodup := hp.support_nodup
  have htail_len : p.support.tail.length = 2 * t := by
    simp [SimpleGraph.Walk.length_support, hlen]
  have htail_get : ∀ k : Fin (2 * t), p.support.tail[k.val]'(by omega) = w k := by
    intro k
    rw [List.getElem_tail, ← SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)]
  have hinj : Function.Injective w := by
    intro a b hab
    have ha : a.val < p.support.tail.length := by omega
    have hb : b.val < p.support.tail.length := by omega
    have h : p.support.tail[a.val] = p.support.tail[b.val] := by
      rw [htail_get a, htail_get b, hab]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)
  have hadj : ∀ k : Fin (2 * t), (cfgGraph π).Adj (w k) (w (finNext h2t k)) := by
    intro k
    simp only [w, finNext]
    by_cases hlast : k.val + 1 = 2 * t
    · rw [hlast, Nat.mod_self, zero_add, show p.getVert (2 * t) = x from by rw [← hlen, p.getVert_length]]
      simpa [SimpleGraph.Walk.getVert_zero] using p.adj_getVert_succ (show 0 < p.length by omega)
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact p.adj_getVert_succ (by omega)
  obtain ⟨c, hc, _⟩ := isActiveSC_of_inj_cycle π ht2 htd w hinj hadj
  exact h0 c hc

private lemma walk_from_seq {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : Fin n → V) (hf : ∀ i : ℕ, (hi : i + 1 < n) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (a b : ℕ) (hab : a ≤ b) (hb : b < n) :
    ∃ p : G.Walk (f ⟨a, by omega⟩) (f ⟨b, hb⟩), p.length = b - a := by
  induction d : b - a generalizing a with
  | zero =>
    have heq : a = b := by omega
    subst heq
    exact ⟨.nil, rfl⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih (a + 1) (by omega) (by omega)
    exact ⟨.cons (hf a (by omega)) q, by simp [hq]⟩

private lemma inj_cycle_of_activeSC {r J q B d : ℕ} {π : CfgPerm r J q B}
    {c : SCTuple r J q B d} (hc : IsActiveSC π c) :
    ∃ w : Fin (2 * c.1.val) → CfgVert r J q B,
      Function.Injective w ∧
      (∀ k : Fin (2 * c.1.val), (cfgGraph π).Adj (w k) (w (finNext (by have := hc.1; omega) k))) ∧
      (∀ k : Fin (2 * c.1.val), ∀ v : Fin (r * B * q), ∀ u : CfgOuter r J q B,
        (w k = Sum.inl v ∧ w (finNext (by have := hc.1; omega) k) = Sum.inr u) ∨
        (w k = Sum.inr u ∧ w (finNext (by have := hc.1; omega) k) = Sum.inl v) →
        ∃ i : Fin c.1.val, c.2.2 i = u ∧ (c.2.1 i = v ∨ c.2.1 (finNext (by have := hc.1; omega) i) = v)) ∧
      (∀ i : Fin c.1.val,
        ∃ k : Fin (2 * c.1.val), w k = Sum.inl (c.2.1 i) ∧
          w (finNext (by have := hc.1; omega) k) = Sum.inr (c.2.2 i)) ∧
      (∀ i : Fin c.1.val,
        ∃ k : Fin (2 * c.1.val), w k = Sum.inr (c.2.2 i) ∧
          w (finNext (by have := hc.1; omega) k) = Sum.inl (c.2.1 (finNext (by have := hc.1; omega) i))) := by
  rcases hc with ⟨ht2, _, hv_inj, hu_inj, he⟩
  set t := c.1.val
  have ht : 0 < t := by omega
  have h2t : 0 < 2 * t := by omega
  let w : Fin (2 * t) → CfgVert r J q B := fun k =>
    if k.val % 2 = 0 then Sum.inl (c.2.1 ⟨k.val / 2, by omega⟩)
    else Sum.inr (c.2.2 ⟨k.val / 2, by omega⟩)
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    simp only [w] at hab
    by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;> simp only [ha, hb, ↓reduceIte] at hab
    · have hi := congrArg Fin.val (hv_inj (Sum.inl.inj hab)); dsimp at hi; exact Fin.ext (by omega)
    · cases hab
    · cases hab
    · have hi := congrArg Fin.val (hu_inj (Sum.inr.inj hab)); dsimp at hi; exact Fin.ext (by omega)
  · intro k
    by_cases hev : k.val % 2 = 0
    · have hk1 : (finNext h2t k).val = k.val + 1 := by
        simp [finNext, Nat.mod_eq_of_lt (show k.val + 1 < 2 * t by omega)]
      simp only [w, hev, ↓reduceIte, hk1, show (k.val + 1) % 2 ≠ 0 by omega,
        show (k.val + 1) / 2 = k.val / 2 by omega]
      exact (he ⟨k.val / 2, by omega⟩).1
    · have hk1 : (finNext h2t k).val = 2 * (finNext ht ⟨k.val / 2, by omega⟩).val := by
        simp only [finNext]
        by_cases hlast : k.val / 2 + 1 = t
        · rw [hlast, Nat.mod_self, show k.val + 1 = 2 * t by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [w, hev, ↓reduceIte, hk1, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      exact (he ⟨k.val / 2, by omega⟩).2
  · intro k v u hcase
    by_cases hev : k.val % 2 = 0
    · have hk1 : (finNext h2t k).val = k.val + 1 := by
        simp [finNext, Nat.mod_eq_of_lt (show k.val + 1 < 2 * t by omega)]
      simp only [w, hev, ↓reduceIte, hk1, show (k.val + 1) % 2 ≠ 0 by omega,
        show (k.val + 1) / 2 = k.val / 2 by omega] at hcase
      rcases hcase with ⟨hv, hu⟩ | ⟨h, _⟩
      · exact ⟨⟨k.val / 2, by omega⟩, Sum.inr.inj hu, Or.inl (Sum.inl.inj hv)⟩
      · cases h
    · have hk1 : (finNext h2t k).val = 2 * (finNext ht ⟨k.val / 2, by omega⟩).val := by
        simp only [finNext]
        by_cases hlast : k.val / 2 + 1 = t
        · rw [hlast, Nat.mod_self, show k.val + 1 = 2 * t by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      simp only [w, hev, ↓reduceIte, hk1, Nat.mul_mod_right,
        Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at hcase
      rcases hcase with ⟨h, _⟩ | ⟨hu, hv⟩
      · cases h
      · exact ⟨⟨k.val / 2, by omega⟩, Sum.inr.inj hu, Or.inr (Sum.inl.inj hv)⟩
  · intro i
    refine ⟨⟨2 * i.val, by omega⟩, ?_, ?_⟩
    · simp [w]
    · have hk1 : (finNext h2t ⟨2 * i.val, by omega⟩).val = 2 * i.val + 1 := by
        simp [finNext, Nat.mod_eq_of_lt (show 2 * i.val + 1 < 2 * t by omega)]
      simp only [w, hk1, show (2 * i.val + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * i.val + 1) / 2 = i.val by omega, Fin.eta]
  · intro i
    refine ⟨⟨2 * i.val + 1, by omega⟩, ?_, ?_⟩
    · simp only [w, show (2 * i.val + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * i.val + 1) / 2 = i.val by omega, Fin.eta]
    · have hk1 : (finNext h2t ⟨2 * i.val + 1, by omega⟩).val = 2 * (finNext ht i).val := by
        simp only [finNext]
        by_cases hlast : i.val + 1 = t
        · rw [hlast, Nat.mod_self, show 2 * i.val + 1 + 1 = 2 * t by omega, Nat.mod_self]
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; ring
      simp only [w, hk1, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_cancel_left _ (by omega : 0 < 2), Fin.eta]

/-- Edge effect of switching `v₁` and `v₂` inside group `g`. -/
private def cfgSwitch {r J q B : ℕ} (π : CfgPerm r J q B) (g : CfgGrp r J)
    (v₁ v₂ : Fin (r * B * q)) : CfgPerm r J q B :=
  Function.update π g (π g * Equiv.swap v₁ v₂)

private lemma cfgSwitch_adj {r J q B : ℕ} (π : CfgPerm r J q B) (g : CfgGrp r J)
    (v₁ v₂ : Fin (r * B * q)) (hne : cfgGroupNbr π g v₁ ≠ cfgGroupNbr π g v₂)
    (v : Fin (r * B * q)) (u : CfgOuter r J q B) :
    cfgAdjRel (cfgSwitch π g v₁ v₂) v u ↔
      (cfgAdjRel π v u ∧ ¬ ((v = v₁ ∧ u = cfgGroupNbr π g v₁) ∨ (v = v₂ ∧ u = cfgGroupNbr π g v₂))) ∨
      ((v = v₁ ∧ u = cfgGroupNbr π g v₂) ∨ (v = v₂ ∧ u = cfgGroupNbr π g v₁)) := by
  have hv_ne : v₁ ≠ v₂ := fun h => hne (by rw [h])
  have hgn : cfgGroupNbr (cfgSwitch π g v₁ v₂) g v = cfgGroupNbr π g (Equiv.swap v₁ v₂ v) := by
    cases g <;> simp [cfgGroupNbr, cfgSwitch]
  rw [cfgAdjRel_iff_groupNbr, cfgAdjRel_iff_groupNbr]
  by_cases hg : cfgOuterGrp u = g
  · subst hg
    rw [hgn]
    by_cases h1 : v = v₁
    · subst h1; simp [Equiv.swap_apply_left, hv_ne, eq_comm]
    · by_cases h2 : v = v₂
      · subst h2; simp [Equiv.swap_apply_right, hv_ne, eq_comm]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2]
  · have hsame : cfgGroupNbr (cfgSwitch π g v₁ v₂) (cfgOuterGrp u) v =
        cfgGroupNbr π (cfgOuterGrp u) v := by
      cases hu : cfgOuterGrp u <;> simp [cfgGroupNbr, cfgSwitch, Function.update_of_ne (hu ▸ hg)]
    have hgu : ∀ z, cfgOuterGrp (cfgGroupNbr π g z) = g := by
      intro z; cases g <;> simp [cfgGroupNbr, cfgOuterGrp]
    have hne1 : u ≠ cfgGroupNbr π g v₁ := fun h => hg (h ▸ hgu v₁)
    have hne2 : u ≠ cfgGroupNbr π g v₂ := fun h => hg (h ▸ hgu v₂)
    simp [hsame, hne1, hne2]

private lemma cfgSwitch_graph_adj {r J q B : ℕ} (π : CfgPerm r J q B) (g : CfgGrp r J)
    (v₁ v₂ : Fin (r * B * q)) (hne : cfgGroupNbr π g v₁ ≠ cfgGroupNbr π g v₂)
    (a b : CfgVert r J q B) :
    (cfgGraph (cfgSwitch π g v₁ v₂)).Adj a b ↔
      ((cfgGraph π).Adj a b ∧
        s(a, b) ≠ s(Sum.inl v₁, Sum.inr (cfgGroupNbr π g v₁)) ∧
        s(a, b) ≠ s(Sum.inl v₂, Sum.inr (cfgGroupNbr π g v₂))) ∨
      s(a, b) = s(Sum.inl v₁, Sum.inr (cfgGroupNbr π g v₂)) ∨
      s(a, b) = s(Sum.inl v₂, Sum.inr (cfgGroupNbr π g v₁)) := by
  have hlr : ∀ (v : Fin (r * B * q)) (u : CfgOuter r J q B),
      (cfgGraph (cfgSwitch π g v₁ v₂)).Adj (Sum.inl v) (Sum.inr u) ↔
        ((cfgGraph π).Adj (Sum.inl v) (Sum.inr u) ∧
          s(Sum.inl v, Sum.inr u) ≠ s(Sum.inl v₁, Sum.inr (cfgGroupNbr π g v₁)) ∧
          s(Sum.inl v, Sum.inr u) ≠ s(Sum.inl v₂, Sum.inr (cfgGroupNbr π g v₂))) ∨
        s(Sum.inl v, Sum.inr u) = s(Sum.inl v₁, Sum.inr (cfgGroupNbr π g v₂)) ∨
        s(Sum.inl v, Sum.inr u) = s(Sum.inl v₂, Sum.inr (cfgGroupNbr π g v₁)) := fun v u => by
    simpa [cfgGraph, Sym2.eq_iff, not_or] using cfgSwitch_adj π g v₁ v₂ hne v u
  rcases a with v | u <;> rcases b with v' | u'
  · simp [cfgGraph]
  · exact hlr v u'
  · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (cfgGraph π), Sym2.eq_swap (a := Sum.inr u)]
    exact hlr v' u
  · simp [cfgGraph]

/-- Unified dichotomy for an active short cycle after a single edge switch:
    either it survives as an active short cycle of `π`, or it yields a walk of length `< d`
    between `{v₁, u₁}` and `{v₂, u₂}` in `π`, or it yields an active short cycle of `π`
    visiting `v₂`. -/
private lemma switch_no_new_short_cycle {r J q B d : ℕ} (π : CfgPerm r J q B) (g : CfgGrp r J)
    (v₁ v₂ : Fin (r * B * q))
    (hdist : ∀ (a b : CfgVert r J q B),
      (a = Sum.inl v₁ ∨ a = Sum.inr (cfgGroupNbr π g v₁)) →
      (b = Sum.inl v₂ ∨ b = Sum.inr (cfgGroupNbr π g v₂)) →
      ∀ p : (cfgGraph π).Walk a b, d ≤ p.length)
    (hd : 6 ≤ d)
    (c : SCTuple r J q B d) (hc' : IsActiveSC (cfgSwitch π g v₁ v₂) c) :
    IsActiveSC π c ∨ ∃ c₀ : SCTuple r J q B d, IsActiveSC π c₀ ∧ ∃ i, c₀.2.1 i = v₂ := by
  set u₁ := cfgGroupNbr π g v₁
  set u₂ := cfgGroupNbr π g v₂
  have hcast_nil : ∀ {x y : CfgVert r J q B} (he : x = y),
      (SimpleGraph.Walk.nil.copy rfl he : (cfgGraph π).Walk x y).length = 0 := fun _ => by simp
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    let hnil : (cfgGraph π).Walk (Sum.inr u₁) (Sum.inr u₂) := SimpleGraph.Walk.nil.copy rfl (congrArg Sum.inr h)
    have hlen := hdist (Sum.inr u₁) (Sum.inr u₂) (Or.inr rfl) (Or.inr rfl) hnil
    have h0 : hnil.length = 0 := hcast_nil (congrArg Sum.inr h)
    omega
  have hv_ne : v₁ ≠ v₂ := fun h => hu_ne (by simp [u₁, u₂, h])
  let eA : Sym2 (CfgVert r J q B) := s(Sum.inl v₂, Sum.inr u₁)
  let eB : Sym2 (CfgVert r J q B) := s(Sum.inl v₁, Sum.inr u₂)
  have hsw_adj : ∀ a b : CfgVert r J q B,
      (cfgGraph (cfgSwitch π g v₁ v₂)).Adj a b ↔
        ((cfgGraph π).Adj a b ∧
          s(a, b) ≠ s(Sum.inl v₁, Sum.inr u₁) ∧ s(a, b) ≠ s(Sum.inl v₂, Sum.inr u₂)) ∨
        s(a, b) = eB ∨ s(a, b) = eA := fun a b => cfgSwitch_graph_adj π g v₁ v₂ hu_ne a b
  set t := c.1.val
  have ht2 : 2 ≤ t := hc'.1
  have htd : 2 * t < d := hc'.2.1
  have h2t : 0 < 2 * t := by omega
  obtain ⟨w, hw_inj, hw_adj, _, hw_e1, hw_e2⟩ := inj_cycle_of_activeSC hc'
  by_cases huses : ∃ k : Fin (2 * t),
      s(w k, w (finNext h2t k)) = eA ∨ s(w k, w (finNext h2t k)) = eB
  · right
    -- Rotate/reverse `w` so that edge `0 -> 1` is `eA` (or `eB` if `eA` is never used).
    have hreorient : ∀ (x y : CfgVert r J q B) (k₀ : Fin (2 * t)),
        s(w k₀, w (finNext h2t k₀)) = s(x, y) →
        ∃ z : Fin (2 * t) → CfgVert r J q B,
          Function.Injective z ∧
          (∀ k : Fin (2 * t), (cfgGraph (cfgSwitch π g v₁ v₂)).Adj (z k) (z (finNext h2t k))) ∧
          (∀ k : Fin (2 * t), ∃ k' : Fin (2 * t), s(z k, z (finNext h2t k)) = s(w k', w (finNext h2t k'))) ∧
          z ⟨0, h2t⟩ = x ∧ z ⟨1, by omega⟩ = y := by
      intro x y k₀ hk₀
      rw [Sym2.eq_iff] at hk₀
      rcases hk₀ with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · refine ⟨fun k => w ⟨(k₀.val + k.val) % (2 * t), Nat.mod_lt _ h2t⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          have h := congrArg Fin.val (hw_inj hab); dsimp at h
          exact Fin.ext (add_mod_inj a.isLt b.isLt h)
        · intro k
          have hnxt : (⟨(k₀.val + (finNext h2t k).val) % (2 * t), Nat.mod_lt _ h2t⟩ : Fin (2 * t)) =
              finNext h2t ⟨(k₀.val + k.val) % (2 * t), Nat.mod_lt _ h2t⟩ := by
            ext; dsimp [finNext]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
          dsimp only; rw [hnxt]; exact hw_adj _
        · intro k
          refine ⟨⟨(k₀.val + k.val) % (2 * t), Nat.mod_lt _ h2t⟩, ?_⟩
          have hnxt : (⟨(k₀.val + (finNext h2t k).val) % (2 * t), Nat.mod_lt _ h2t⟩ : Fin (2 * t)) =
              finNext h2t ⟨(k₀.val + k.val) % (2 * t), Nat.mod_lt _ h2t⟩ := by
            ext; dsimp [finNext]; rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
          dsimp only; rw [hnxt]
        · simp [Nat.mod_eq_of_lt k₀.isLt, hx]
        · simpa [finNext] using hy
      · let k₁ := finNext h2t k₀
        refine ⟨fun k => w ⟨(k₁.val + 2 * t - k.val) % (2 * t), Nat.mod_lt _ h2t⟩, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          have h := congrArg Fin.val (hw_inj hab); dsimp at h
          exact Fin.ext (sub_mod_inj a.isLt b.isLt h)
        · intro k
          have hnxt : finNext h2t ⟨(k₁.val + 2 * t - (finNext h2t k).val) % (2 * t), Nat.mod_lt _ h2t⟩ =
              ⟨(k₁.val + 2 * t - k.val) % (2 * t), Nat.mod_lt _ h2t⟩ := by
            ext; simp only [finNext]
            by_cases hlast : k.val + 1 = 2 * t
            · rw [hlast, Nat.mod_self, Nat.sub_zero,
                Nat.add_mod_right, Nat.mod_eq_of_lt k₁.isLt,
                show k₁.val + 2 * t - k.val = k₁.val + 1 by omega]
            · rw [Nat.mod_eq_of_lt (show k.val + 1 < 2 * t by omega), Nat.mod_add_mod,
                show k₁.val + 2 * t - (k.val + 1) + 1 = k₁.val + 2 * t - k.val by omega]
          dsimp only; rw [← hnxt]; exact (hw_adj _).symm
        · intro k
          refine ⟨⟨(k₁.val + 2 * t - (finNext h2t k).val) % (2 * t), Nat.mod_lt _ h2t⟩, ?_⟩
          have hnxt : finNext h2t ⟨(k₁.val + 2 * t - (finNext h2t k).val) % (2 * t), Nat.mod_lt _ h2t⟩ =
              ⟨(k₁.val + 2 * t - k.val) % (2 * t), Nat.mod_lt _ h2t⟩ := by
            ext; simp only [finNext]
            by_cases hlast : k.val + 1 = 2 * t
            · rw [hlast, Nat.mod_self, Nat.sub_zero,
                Nat.add_mod_right, Nat.mod_eq_of_lt k₁.isLt,
                show k₁.val + 2 * t - k.val = k₁.val + 1 by omega]
            · rw [Nat.mod_eq_of_lt (show k.val + 1 < 2 * t by omega), Nat.mod_add_mod,
                show k₁.val + 2 * t - (k.val + 1) + 1 = k₁.val + 2 * t - k.val by omega]
          dsimp only; rw [← hnxt, Sym2.eq_swap]
        · simp [k₁, Nat.add_mod_right, Nat.mod_eq_of_lt k₁.isLt, hx]
        · have : (k₁.val + 2 * t - 1) % (2 * t) = k₀.val := by
            simp only [k₁, finNext]
            by_cases hlast : k₀.val + 1 = 2 * t
            · rw [hlast, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
            · have hk₀_lt : k₀.val + 1 < 2 * t := by omega
              rw [Nat.mod_eq_of_lt hk₀_lt, show k₀.val + 1 + 2 * t - 1 = k₀.val + 2 * t by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
          simp [this, hy]
    by_cases hA : ∃ k : Fin (2 * t), s(w k, w (finNext h2t k)) = eA
    · rcases hA with ⟨k₀, hk₀⟩
      obtain ⟨z, hz_inj, hz_adj, _, hz0, hz1⟩ := hreorient (Sum.inr u₁) (Sum.inl v₂) k₀
        (by simpa [eA, Sym2.eq_swap] using hk₀)
      have hz_noA : ∀ k : ℕ, 1 ≤ k → (hk : k + 1 < 2 * t) →
          s(z ⟨k, by omega⟩, z ⟨k + 1, hk⟩) ≠ eA := by
        intro k hk1 hk h
        rw [show eA = s(z ⟨0, h2t⟩, z ⟨1, by omega⟩) by simp [eA, hz0, hz1, Sym2.eq_swap],
          Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Fin.val (hz_inj h1); dsimp at this; omega
        · have := congrArg Fin.val (hz_inj h2); dsimp at this; omega
      by_cases hB : ∃ k : ℕ, 1 ≤ k ∧ ∃ hk : k + 1 < 2 * t,
          s(z ⟨k, by omega⟩, z ⟨k + 1, hk⟩) = eB
      · set k₁ := Nat.find hB
        obtain ⟨hk1_ge, hk1_lt, hk1_eq⟩ := Nat.find_spec hB
        have hk1_min : ∀ k : ℕ, 1 ≤ k → (_hlt : k < k₁) →
            (cfgGraph π).Adj (z ⟨k, by omega⟩) (z ⟨k + 1, by omega⟩) := by
          intro k h1 hlt'
          have had := hz_adj ⟨k, by omega⟩
          rw [show finNext h2t ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ from
            Fin.ext (by simp [finNext, Nat.mod_eq_of_lt (show k + 1 < 2 * t by omega)])] at had
          rw [hsw_adj] at had
          rcases had with ⟨hπ, _, _⟩ | hB' | hA'
          · exact hπ
          · exact absurd ⟨h1, by omega, hB'⟩ (Nat.find_min hB hlt')
          · exact absurd hA' (hz_noA k h1 (by omega))
        obtain ⟨qw, hqw⟩ := walk_from_seq
          (fun i : Fin k₁ => z ⟨i.val + 1, by omega⟩)
          (fun i hi => by simpa [Nat.add_assoc] using hk1_min (i + 1) (by omega) hi)
          0 (k₁ - 1) (Nat.zero_le _) (by omega)
        rw [Sym2.eq_iff] at hk1_eq
        rcases hk1_eq with ⟨hv1, _⟩ | ⟨hu2, _⟩
        · exfalso
          have hstart : (z ⟨0 + 1, by omega⟩) = Sum.inl v₂ := hz1
          have hend : (z ⟨k₁ - 1 + 1, by omega⟩) = Sum.inl v₁ := by
            convert hv1 using 2; exact Fin.ext (by dsimp; omega)
          let qw' := (qw.copy hstart hend).reverse
          have := hdist (Sum.inl v₁) (Sum.inl v₂) (Or.inl rfl) (Or.inl rfl) qw'
          simp only [qw', SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, hqw] at this
          omega
        · have hk1_odd : k₁ % 2 = 0 := by
            have hpar : ∀ i : ℕ, (_hi : i < k₁) →
                (z ⟨i + 1, by omega⟩).isLeft = decide (i % 2 = 0) := by
              intro i
              induction i with
              | zero => intro _; simp [hz1]
              | succ m ihm =>
                intro hm
                have had := hk1_min (m + 1) (by omega) hm
                have prev := ihm (by omega)
                cases ha : z ⟨m + 1, by omega⟩ <;> cases hb : z ⟨m + 2, by omega⟩ <;>
                  simp [ha, hb, cfgGraph] at had prev ⊢ <;> omega
            have h := hpar (k₁ - 1) (by omega)
            rw [show (⟨k₁ - 1 + 1, by omega⟩ : Fin (2 * t)) = ⟨k₁, by omega⟩ from
              Fin.ext (by dsimp; omega), hu2] at h
            simp at h; omega
          have hk1_ne2 : k₁ ≠ 2 := by
            intro h2
            have had' := hz_adj ⟨1, by omega⟩
            rw [show finNext h2t ⟨1, by omega⟩ = ⟨k₁, by omega⟩ from
              Fin.ext (by simp [finNext, h2, Nat.mod_eq_of_lt (show 2 < 2 * t by omega)]),
              hz1, hu2, hsw_adj] at had'
            rcases had' with ⟨_, _, hne2⟩ | hB' | hA'
            · exact hne2 rfl
            · rw [Sym2.eq_iff] at hB'
              rcases hB' with ⟨h, _⟩ | ⟨h, _⟩
              · exact hv_ne (Sum.inl.inj h).symm
              · cases h
            · rw [Sym2.eq_iff] at hA'
              rcases hA' with ⟨_, h⟩ | ⟨h, _⟩
              · exact hu_ne (Sum.inr.inj h).symm
              · cases h
          let m := k₁ / 2
          have hm2 : 2 ≤ m := by omega
          have hmd : 2 * m < d := by omega
          have h2m : 0 < 2 * m := by omega
          let z' : Fin (2 * m) → CfgVert r J q B := fun k => z ⟨k.val + 1, by omega⟩
          have hz'_inj : Function.Injective z' := by
            intro a b hab
            have := congrArg Fin.val (hz_inj hab); dsimp at this; exact Fin.ext (by omega)
          have hz'_adj : ∀ k : Fin (2 * m), (cfgGraph π).Adj (z' k) (z' (finNext h2m k)) := by
            intro k
            by_cases hlast : k.val + 1 = 2 * m
            · have ha : z' k = Sum.inr u₂ := by
                change z ⟨k.val + 1, by omega⟩ = Sum.inr u₂
                convert hu2 using 2; exact Fin.ext (by dsimp; omega)
              have hb : z' (finNext h2m k) = Sum.inl v₂ := by
                change z ⟨(k.val + 1) % (2 * m) + 1, by have := Nat.mod_lt (k.val + 1) h2m; omega⟩ = Sum.inl v₂
                convert hz1 using 2; exact Fin.ext (by simp [hlast])
              rw [ha, hb]
              exact (cfgAdjRel_iff_groupNbr π v₂ u₂).mpr (by
                cases g <;> simp [u₂, cfgGroupNbr, cfgOuterGrp])
            · simp only [z', finNext, Nat.mod_eq_of_lt (show k.val + 1 < 2 * m by omega)]
              exact hk1_min (k.val + 1) (by omega) (by omega)
          obtain ⟨c₀, hc₀, hmem⟩ := isActiveSC_of_inj_cycle π hm2 hmd z' hz'_inj hz'_adj
          exact ⟨c₀, hc₀, hmem ⟨0, h2m⟩ v₂ hz1⟩
      · exfalso
        push Not at hB
        obtain ⟨qw, hqw⟩ := walk_from_seq
          (fun i : Fin (2 * t) => z ⟨(i.val + 1) % (2 * t), Nat.mod_lt _ h2t⟩)
          (fun i hi => by
            have had := hz_adj ⟨(i + 1) % (2 * t), Nat.mod_lt _ h2t⟩
            have hnxt : finNext h2t ⟨(i + 1) % (2 * t), Nat.mod_lt _ h2t⟩ =
                ⟨(i + 1 + 1) % (2 * t), Nat.mod_lt _ h2t⟩ := by
              ext; simp [finNext, Nat.mod_add_mod]
            rw [hnxt, hsw_adj] at had
            rcases had with ⟨hπ, _, _⟩ | hB' | hA'
            · exact hπ
            · by_cases hlast : i + 1 + 1 = 2 * t
              · simp only [hlast, Nat.mod_self, Nat.mod_eq_of_lt (show i + 1 < 2 * t by omega),
                  hz0, eB, Sym2.eq_iff] at hB'
                rcases hB' with ⟨_, h⟩ | ⟨_, h⟩
                · exact absurd (Sum.inr.inj h) hu_ne
                · cases h
              · simp only [Nat.mod_eq_of_lt (show i + 1 < 2 * t by omega),
                  Nat.mod_eq_of_lt (show i + 1 + 1 < 2 * t by omega)] at hB'
                exact absurd hB' (hB (i + 1) (by omega) (by omega))
            · by_cases hlast : i + 1 + 1 = 2 * t
              · simp only [hlast, Nat.mod_self, Nat.mod_eq_of_lt (show i + 1 < 2 * t by omega)] at hA'
                rw [show eA = s(z ⟨0, h2t⟩, z ⟨1, by omega⟩) by simp [eA, hz0, hz1, Sym2.eq_swap],
                  Sym2.eq_iff] at hA'
                rcases hA' with ⟨h1, _⟩ | ⟨h1, _⟩
                · have := congrArg Fin.val (hz_inj h1); dsimp at this; omega
                · have := congrArg Fin.val (hz_inj h1); dsimp at this; omega
              · simp only [Nat.mod_eq_of_lt (show i + 1 < 2 * t by omega),
                  Nat.mod_eq_of_lt (show i + 1 + 1 < 2 * t by omega)] at hA'
                exact absurd hA' (hz_noA (i + 1) (by omega) (by omega)))
          0 (2 * t - 1) (Nat.zero_le _) (by omega)
        have hstart : z ⟨(0 + 1) % (2 * t), Nat.mod_lt _ h2t⟩ = Sum.inl v₂ := by
          convert hz1 using 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < 2 * t by omega)])
        have hend : z ⟨(2 * t - 1 + 1) % (2 * t), Nat.mod_lt _ h2t⟩ = Sum.inr u₁ := by
          convert hz0 using 2; exact Fin.ext (by simp [show 2 * t - 1 + 1 = 2 * t by omega])
        have := hdist (Sum.inr u₁) (Sum.inl v₂) (Or.inr rfl) (Or.inl rfl) (qw.copy hstart hend).reverse
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, hqw] at this
        omega
    · exfalso
      push Not at hA
      rcases huses with ⟨k₀, hA' | hk₀⟩
      · exact hA k₀ hA'
      obtain ⟨z, hz_inj, hz_adj, hz_edges, hz0, hz1⟩ := hreorient (Sum.inl v₁) (Sum.inr u₂) k₀
        (by simpa [eB] using hk₀)
      obtain ⟨qw, hqw⟩ := walk_from_seq
        (fun i : Fin (2 * t) => z ⟨(i.val + 1) % (2 * t), Nat.mod_lt _ h2t⟩)
        (fun i hi => by
          have had := hz_adj ⟨(i + 1) % (2 * t), Nat.mod_lt _ h2t⟩
          have hnxt : finNext h2t ⟨(i + 1) % (2 * t), Nat.mod_lt _ h2t⟩ =
              ⟨(i + 1 + 1) % (2 * t), Nat.mod_lt _ h2t⟩ := by
            ext; simp [finNext, Nat.mod_add_mod]
          rw [hnxt, hsw_adj] at had
          rcases had with ⟨hπ, _, _⟩ | hB' | hA'
          · exact hπ
          · exfalso
            rw [show eB = s(z ⟨0, h2t⟩, z ⟨1, by omega⟩) by simp [eB, hz0, hz1],
              Sym2.eq_iff] at hB'
            rcases hB' with ⟨h1, _⟩ | ⟨h1, h2⟩
            · have := congrArg Fin.val (hz_inj h1); dsimp at this
              rw [Nat.mod_eq_of_lt (show i + 1 < 2 * t by omega)] at this; omega
            · have ha := congrArg Fin.val (hz_inj h1); dsimp at ha
              have hb := congrArg Fin.val (hz_inj h2); dsimp at hb
              rw [Nat.mod_eq_of_lt (show i + 1 < 2 * t by omega)] at ha
              by_cases hlast : i + 1 + 1 = 2 * t
              · omega
              · rw [Nat.mod_eq_of_lt (show i + 1 + 1 < 2 * t by omega)] at hb; omega
          · exfalso
            obtain ⟨k', hk'⟩ := hz_edges ⟨(i + 1) % (2 * t), Nat.mod_lt _ h2t⟩
            rw [hnxt] at hk'
            exact hA k' (hk'.symm.trans hA'))
        0 (2 * t - 1) (Nat.zero_le _) (by omega)
      have hstart : z ⟨(0 + 1) % (2 * t), Nat.mod_lt _ h2t⟩ = Sum.inr u₂ := by
        convert hz1 using 2; exact Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < 2 * t by omega)])
      have hend : z ⟨(2 * t - 1 + 1) % (2 * t), Nat.mod_lt _ h2t⟩ = Sum.inl v₁ := by
        convert hz0 using 2; exact Fin.ext (by simp [show 2 * t - 1 + 1 = 2 * t by omega])
      have := hdist (Sum.inl v₁) (Sum.inr u₂) (Or.inl rfl) (Or.inr rfl) (qw.copy hstart hend).reverse
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_copy, hqw] at this
      omega
  · left
    push Not at huses
    refine ⟨ht2, htd, hc'.2.2.1, hc'.2.2.2.1, fun i => ?_⟩
    constructor
    · obtain ⟨k, hwk, hwk1⟩ := hw_e1 i
      have had := hw_adj k
      rw [hsw_adj] at had
      rcases had with ⟨hπ, _, _⟩ | hB | hA
      · simpa [hwk, hwk1, cfgGraph] using hπ
      · exact absurd hB (huses k).2
      · exact absurd hA (huses k).1
    · obtain ⟨k, hwk, hwk1⟩ := hw_e2 i
      have had := hw_adj k
      rw [hsw_adj] at had
      rcases had with ⟨hπ, _, _⟩ | hB | hA
      · simpa [hwk, hwk1, cfgGraph] using hπ
      · exact absurd hB (huses k).2
      · exact absurd hA (huses k).1

/-! #### Part 5b: Switching, concentration, `exists_good_lr_graph`, and `theorem_lower` -/

private noncomputable def cfgProp1Sum {r J q B k : ℕ} (π : CfgPerm r J q B)
    (a : Fin r → Fin (r * q) → Alpha k) (f : Selector k) : ℝ :=
  ∑ v : Fin (r * B * q), selectorPhi f (fun i => a i (cfgPOwner (π (Sum.inl i) v)))

private noncomputable def cfgProp2Count {r J q B : ℕ} (π : CfgPerm r J q B)
    (A A' : Finset (Fin (r * B * q))) : ℕ :=
  (Finset.univ.filter fun w : Fin J × Fin (B * q) =>
    (∃ v ∈ A, cfgWOwner (π (Sum.inr w.1) v) = w.2) ∧
    (∃ v' ∈ A', cfgWOwner (π (Sum.inr w.1) v') = w.2)).card

private lemma cfgProp1Sum_switch_le {r J q B k : ℕ} (π : CfgPerm r J q B) (g : CfgGrp r J)
    (v₁ v₂ : Fin (r * B * q)) (a : Fin r → Fin (r * q) → Alpha k) (f : Selector k) :
    |cfgProp1Sum (cfgSwitch π g v₁ v₂) a f - cfgProp1Sum π a f| ≤ 2 * (k + 1 : ℝ) := by
  let φ : CfgPerm r J q B → Fin (r * B * q) → ℝ := fun ρ v =>
    selectorPhi f (fun i => a i (cfgPOwner (ρ (Sum.inl i) v)))
  rw [cfgProp1Sum, cfgProp1Sum, ← Finset.sum_sub_distrib]
  have hpt : ∀ v : Fin (r * B * q),
      |φ (cfgSwitch π g v₁ v₂) v - φ π v| ≤
        (if v = v₁ then (k + 1 : ℝ) else 0) + (if v = v₂ then (k + 1 : ℝ) else 0) := by
    intro v
    by_cases h1 : v = v₁
    · subst h1
      have ha0 := selectorPhi_nonneg f (fun i => a i (cfgPOwner (cfgSwitch π g v v₂ (Sum.inl i) v)))
      have ha1 := selectorPhi_le_k f (fun i => a i (cfgPOwner (cfgSwitch π g v v₂ (Sum.inl i) v)))
      have hb0 := selectorPhi_nonneg f (fun i => a i (cfgPOwner (π (Sum.inl i) v)))
      have hb1 := selectorPhi_le_k f (fun i => a i (cfgPOwner (π (Sum.inl i) v)))
      have habs : |φ (cfgSwitch π g v v₂) v - φ π v| ≤ (k + 1 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [↓reduceIte]; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    · by_cases h2 : v = v₂
      · subst h2
        have ha0 := selectorPhi_nonneg f (fun i => a i (cfgPOwner (cfgSwitch π g v₁ v (Sum.inl i) v)))
        have ha1 := selectorPhi_le_k f (fun i => a i (cfgPOwner (cfgSwitch π g v₁ v (Sum.inl i) v)))
        have hb0 := selectorPhi_nonneg f (fun i => a i (cfgPOwner (π (Sum.inl i) v)))
        have hb1 := selectorPhi_le_k f (fun i => a i (cfgPOwner (π (Sum.inl i) v)))
        have habs : |φ (cfgSwitch π g v₁ v) v - φ π v| ≤ (k + 1 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
        simp only [h1, ↓reduceIte]; linarith
      · have heq : φ (cfgSwitch π g v₁ v₂) v = φ π v := by
          simp only [φ]; congr 1; funext i
          cases g with
          | inl t =>
            by_cases hit : i = t
            · subst hit; simp [cfgSwitch, Equiv.swap_apply_of_ne_of_ne h1 h2]
            · simp [cfgSwitch, Function.update_of_ne (show (Sum.inl i : CfgGrp r J) ≠ Sum.inl t by simp [hit])]
          | inr _ => simp [cfgSwitch]
        simp [h1, h2, heq]
  calc |∑ v, (φ (cfgSwitch π g v₁ v₂) v - φ π v)|
      ≤ ∑ v, |φ (cfgSwitch π g v₁ v₂) v - φ π v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, ((if v = v₁ then (k + 1 : ℝ) else 0) + (if v = v₂ then (k + 1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun v _ => hpt v
    _ = 2 * (k + 1 : ℝ) := by rw [Finset.sum_add_distrib]; simp; ring

private lemma cfgProp2Count_switch_le {r J q B : ℕ} (π : CfgPerm r J q B) (g : CfgGrp r J)
    (v₁ v₂ : Fin (r * B * q)) (A A' : Finset (Fin (r * B * q))) :
    |((cfgProp2Count (cfgSwitch π g v₁ v₂) A A' : ℕ) : ℝ) -
      ((cfgProp2Count π A A' : ℕ) : ℝ)| ≤ 2 := by
  let P : CfgPerm r J q B → Fin J × Fin (B * q) → Prop := fun ρ w =>
    (∃ v ∈ A, cfgWOwner (ρ (Sum.inr w.1) v) = w.2) ∧
    (∃ v' ∈ A', cfgWOwner (ρ (Sum.inr w.1) v') = w.2)
  cases g with
  | inl i =>
    have heq : cfgProp2Count (cfgSwitch π (Sum.inl i) v₁ v₂) A A' = cfgProp2Count π A A' := by
      simp [cfgProp2Count, cfgSwitch]
    simp [heq]
  | inr t =>
    set w₁ : Fin J × Fin (B * q) := (t, cfgWOwner (π (Sum.inr t) v₁))
    set w₂ : Fin J × Fin (B * q) := (t, cfgWOwner (π (Sum.inr t) v₂))
    have hsame : ∀ w : Fin J × Fin (B * q), w ≠ w₁ → w ≠ w₂ →
        (P (cfgSwitch π (Sum.inr t) v₁ v₂) w ↔ P π w) := by
      intro ⟨j, y⟩ h1 h2
      by_cases hjt : j = t
      · subst hjt
        have hy1 : cfgWOwner (π (Sum.inr j) v₁) ≠ y := fun h => h1 (by simp [w₁, h])
        have hy2 : cfgWOwner (π (Sum.inr j) v₂) ≠ y := fun h => h2 (by simp [w₂, h])
        have hfib : ∀ v : Fin (r * B * q),
            cfgWOwner (cfgSwitch π (Sum.inr j) v₁ v₂ (Sum.inr j) v) = y ↔
              cfgWOwner (π (Sum.inr j) v) = y := by
          intro v
          simp only [cfgSwitch, Function.update_self, Equiv.Perm.coe_mul, Function.comp_apply]
          by_cases hv1 : v = v₁
          · subst hv1; simp [hy1, hy2]
          · by_cases hv2 : v = v₂
            · subst hv2; simp [hy1, hy2]
            · simp [Equiv.swap_apply_of_ne_of_ne hv1 hv2]
        simp only [P, hfib]
      · simp [P, cfgSwitch, Function.update_of_ne (show (Sum.inr j : CfgGrp r J) ≠ Sum.inr t by simp [hjt])]
    have hcard_rw : ∀ ρ : CfgPerm r J q B, ((cfgProp2Count ρ A A' : ℕ) : ℝ) =
        ∑ w : Fin J × Fin (B * q), if P ρ w then (1 : ℝ) else 0 := by
      intro ρ; simp only [cfgProp2Count, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, P]
    rw [hcard_rw, hcard_rw, ← Finset.sum_sub_distrib]
    calc |∑ w, ((if P (cfgSwitch π (Sum.inr t) v₁ v₂) w then (1 : ℝ) else 0) -
            if P π w then (1 : ℝ) else 0)|
        ≤ ∑ w, |(if P (cfgSwitch π (Sum.inr t) v₁ v₂) w then (1 : ℝ) else 0) -
            if P π w then (1 : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w : Fin J × Fin (B * q), ((if w = w₁ then (1 : ℝ) else 0) +
            if w = w₂ then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases h1 : w = w₁
          · subst h1; simp only [↓reduceIte]; split_ifs <;> norm_num
          · by_cases h2 : w = w₂
            · subst h2; simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
            · simp only [h1, h2, ↓reduceIte, hsame w h1 h2, sub_self, abs_zero, add_zero, le_rfl]
      _ = 2 := by rw [Finset.sum_add_distrib]; simp; norm_num

private lemma eliminate_short_cycles {r J q B d k : ℕ}
    (hr : 1 ≤ r) (hB : 1 ≤ B) (hd : 6 ≤ d)
    (π : CfgPerm r J q B)
    (hroom : d * scCount (d := d) π + (max B (r + J) + 1) ^ (d + 1) < r * B * q) :
    ∃ π₁ : CfgPerm r J q B,
      GirthAtLeast (cfgGraph π₁) d ∧
      (∀ a f, cfgProp1Sum (k := k) π₁ a f ≤
        cfgProp1Sum π a f + 2 * (k + 1 : ℝ) * (scCount (d := d) π : ℝ)) ∧
      (∀ A A', ((cfgProp2Count π A A' : ℕ) : ℝ) ≤
        ((cfgProp2Count π₁ A A' : ℕ) : ℝ) + 2 * (scCount (d := d) π : ℝ)) := by
  suffices h : ∀ n : ℕ, ∀ π : CfgPerm r J q B,
      scCount (d := d) π ≤ n →
      d * n + (max B (r + J) + 1) ^ (d + 1) < r * B * q →
      ∃ π₁ : CfgPerm r J q B,
        GirthAtLeast (cfgGraph π₁) d ∧
        (∀ a f, cfgProp1Sum (k := k) π₁ a f ≤
          cfgProp1Sum π a f + 2 * (k + 1 : ℝ) * (n : ℝ)) ∧
        (∀ A A', ((cfgProp2Count π A A' : ℕ) : ℝ) ≤
          ((cfgProp2Count π₁ A A' : ℕ) : ℝ) + 2 * (n : ℝ)) from
    h (scCount (d := d) π) π le_rfl hroom
  intro n
  induction n with
  | zero =>
    intro π h0 _
    refine ⟨π, girth_of_no_activeSC π fun c hc => ?_, fun _ _ => by simp, fun _ _ => by simp⟩
    have hpos : 0 < scCount (d := d) π :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    omega
  | succ m ih =>
    intro π hle hrm
    by_cases hempty : scCount (d := d) π = 0
    · have hdm : d * m ≤ d * (m + 1) := Nat.mul_le_mul_left d (Nat.le_succ m)
      obtain ⟨π₁, hg, hp1, hp2⟩ := ih π (by omega) (by omega)
      refine ⟨π₁, hg, fun a f => ?_, fun A A' => ?_⟩
      · have := hp1 a f; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
      · have := hp2 A A'; push_cast; linarith
    obtain ⟨c₀, hc₀_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    have hc₀ : IsActiveSC π c₀ := (Finset.mem_filter.mp hc₀_mem).2
    have ht_pos : 0 < c₀.1.val := by have := hc₀.1; omega
    let v₁ : Fin (r * B * q) := c₀.2.1 ⟨0, ht_pos⟩
    let u₁ : CfgOuter r J q B := c₀.2.2 ⟨0, ht_pos⟩
    let g : CfgGrp r J := cfgOuterGrp u₁
    have hu₁_eq : cfgGroupNbr π g v₁ = u₁ := (cfgAdjRel_iff_groupNbr π v₁ u₁).mp (hc₀.2.2.2.2 ⟨0, ht_pos⟩).1
    let activeSet := Finset.univ.filter fun c : SCTuple r J q B d => IsActiveSC π c
    let badCyc : Finset (Fin (r * B * q)) := activeSet.biUnion fun c => Finset.univ.image c.2.1
    let badBall : Finset (Fin (r * B * q)) :=
      Finset.univ.filter fun v : Fin (r * B * q) =>
        ∃ p : (cfgGraph π).Walk (Sum.inl v₁) (Sum.inl v), p.length ≤ d + 1
    have hbadCyc : badCyc.card ≤ d * (m + 1) := by
      calc badCyc.card ≤ ∑ c ∈ activeSet, (Finset.univ.image c.2.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ activeSet, d := Finset.sum_le_sum fun c hc => by
            have := (Finset.mem_filter.mp hc).2.2.1
            exact Finset.card_image_le.trans (by simp only [Finset.card_fin]; omega)
        _ = activeSet.card * d := by simp
        _ ≤ (m + 1) * d := Nat.mul_le_mul_right _ hle
        _ = d * (m + 1) := Nat.mul_comm _ _
    have hbadBall : badBall.card ≤ (max B (r + J) + 1) ^ (d + 1) := by
      have h1 := cfg_ball_card_le (cfgGraph π) (max B (r + J)) (cfg_maxDegLe hr hB π)
        (Sum.inl v₁) (d + 1)
      refine (Finset.card_le_card_of_injOn Sum.inl ?_ ?_).trans h1
      · intro v hv
        rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      · intro x _ y _ h; exact Sum.inl.inj h
    have hunion : (badCyc ∪ badBall).card < (Finset.univ : Finset (Fin (r * B * q))).card := by
      have h1 := Finset.card_union_le badCyc badBall
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨v₂, _, hv₂_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
    have hv₂_nocyc : ∀ c : SCTuple r J q B d, IsActiveSC π c → ∀ i, c.2.1 i ≠ v₂ := by
      intro c hc i hi
      apply hv₂_not
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩⟩)
    have hv₂_far : ∀ p : (cfgGraph π).Walk (Sum.inl v₁) (Sum.inl v₂), d + 2 ≤ p.length := by
      intro p
      by_contra hlt
      apply hv₂_not
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, by omega⟩)
    have hu₁_adj : (cfgGraph π).Adj (Sum.inl v₁) (Sum.inr u₁) := (cfgAdjRel_iff_groupNbr π v₁ u₁).mpr hu₁_eq
    have hu₂_adj : (cfgGraph π).Adj (Sum.inl v₂) (Sum.inr (cfgGroupNbr π g v₂)) :=
      (cfgAdjRel_iff_groupNbr π v₂ _).mpr (by cases g <;> simp [cfgGroupNbr, cfgOuterGrp])
    have hdist : ∀ a b : CfgVert r J q B,
        (a = Sum.inl v₁ ∨ a = Sum.inr (cfgGroupNbr π g v₁)) →
        (b = Sum.inl v₂ ∨ b = Sum.inr (cfgGroupNbr π g v₂)) →
        ∀ p : (cfgGraph π).Walk a b, d ≤ p.length := by
      intro a b ha hb p
      rw [hu₁_eq] at ha
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · have := hv₂_far p; omega
      · have := hv₂_far (p.concat hu₂_adj.symm); simp at this; omega
      · have := hv₂_far (.cons hu₁_adj p); simp at this; omega
      · have := hv₂_far ((SimpleGraph.Walk.cons hu₁_adj p).concat hu₂_adj.symm); simp at this; omega
    let π' := cfgSwitch π g v₁ v₂
    have hsub : Finset.univ.filter (IsActiveSC (d := d) π') ⊂ activeSet := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun c hc => ?_, fun heq => ?_⟩
      · rcases switch_no_new_short_cycle π g v₁ v₂ hdist hd c (Finset.mem_filter.mp hc).2 with h | ⟨c₁, hc₁, i, hi⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · exact absurd hi (hv₂_nocyc c₁ hc₁ i)
      · have hc₀' : IsActiveSC π' c₀ := by
          change c₀ ∈ activeSet at hc₀_mem
          rw [← heq] at hc₀_mem; exact (Finset.mem_filter.mp hc₀_mem).2
        have had := (hc₀'.2.2.2.2 ⟨0, ht_pos⟩).1
        have hu_ne : cfgGroupNbr π g v₁ ≠ cfgGroupNbr π g v₂ := by
          intro h
          let hnil : (cfgGraph π).Walk (Sum.inr (cfgGroupNbr π g v₁)) (Sum.inr (cfgGroupNbr π g v₂)) :=
            SimpleGraph.Walk.nil.copy rfl (congrArg Sum.inr h)
          have := hdist _ _ (Or.inr rfl) (Or.inr rfl) hnil
          simp only [hnil, SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil] at this
          omega
        have hv_ne : v₁ ≠ v₂ := fun h => hu_ne (by simp [h])
        rw [cfgSwitch_adj π g v₁ v₂ hu_ne] at had
        rcases had with ⟨_, hnot⟩ | ⟨_, h2⟩ | ⟨h2, _⟩
        · exact hnot (Or.inl ⟨rfl, hu₁_eq.symm⟩)
        · exact hu_ne (hu₁_eq.trans h2)
        · exact hv_ne h2
    have hsc_lt : scCount (d := d) π' ≤ m := by
      have hcard := Finset.card_lt_card hsub
      change scCount (d := d) π' < scCount (d := d) π at hcard
      omega
    have hdm : d * m ≤ d * (m + 1) := Nat.mul_le_mul_left d (Nat.le_succ m)
    obtain ⟨π₁, hg, hp1, hp2⟩ := ih π' hsc_lt (by omega)
    refine ⟨π₁, hg, fun a f => ?_, fun A A' => ?_⟩
    · have hd1 := (abs_le.mp (cfgProp1Sum_switch_le π g v₁ v₂ a f)).2
      have := hp1 a f; push_cast; linarith
    · have hd2 := (abs_le.mp (cfgProp2Count_switch_le π g v₁ v₂ A A')).1
      have := hp2 A A'; push_cast; linarith

private lemma exists_cycle_of_minDeg_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : Finset V) (hTne : T.Nonempty)
    (hdeg : ∀ x ∈ T, 2 ≤ (T.filter fun y => G.Adj x y).card) :
    ∃ (t : ℕ) (w : Fin t → V), 3 ≤ t ∧ Function.Injective w ∧
      (∀ i : Fin t, w i ∈ T) ∧
      (∀ i : Fin t, G.Adj (w i) (w ⟨(i.val + 1) % t, Nat.mod_lt _ (Fin.pos i)⟩)) := by
  let Good : ℕ → Prop := fun m =>
    ∃ L : List V, L.length = m ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ T) ∧ L.IsChain G.Adj
  rcases hTne with ⟨x₀, hx₀⟩
  have h1 : Good 1 := ⟨[x₀], rfl, List.nodup_singleton x₀, fun x hx => by simp_all, by simp⟩
  have hbdd : ∀ m, Good m → m ≤ T.card := by
    rintro m ⟨L, rfl, hnd, hmem, _⟩
    rw [← L.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun x hx => hmem x (List.mem_toFinset.mp hx)
  let m := Nat.findGreatest Good T.card
  have hm_good : Good m := Nat.findGreatest_spec (hbdd 1 h1) h1
  have hm_ge1 : 1 ≤ m := Nat.le_findGreatest (hbdd 1 h1) h1
  have hm_max : ∀ k, m < k → ¬ Good k := by
    intro k hk hgk
    have h1 := Nat.le_findGreatest (hbdd k hgk) hgk
    omega
  rcases hm_good with ⟨L, hLlen, hLnd, hLmem, hLch⟩
  cases L with
  | nil => simp at hLlen; omega
  | cons z rest =>
    have hzT : z ∈ T := hLmem z (List.mem_cons_self ..)
    have hdz : 2 ≤ (T.filter fun y => G.Adj z y).card := hdeg z hzT
    have hex_w : ∃ w ∈ T, G.Adj z w ∧ ∀ (y : V) (r' : List V), rest = y :: r' → w ≠ y := by
      cases rest with
      | nil =>
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (T.filter fun y => G.Adj z y).card)
        exact ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2, fun _ _ h => by cases h⟩
      | cons y r' =>
        obtain ⟨w, hw, hwy⟩ := Finset.exists_mem_ne hdz y
        refine ⟨w, (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2, fun y' _ heq => ?_⟩
        cases heq; exact hwy
    rcases hex_w with ⟨w, hwT, hzw, hw_ne1⟩
    have hw_in : w ∈ z :: rest := by
      by_contra hnot
      refine hm_max (m + 1) (by omega) ⟨w :: z :: rest, by simp [hLlen],
        List.nodup_cons.mpr ⟨hnot, hLnd⟩, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact hwT
        · exact hLmem x hx'
      · exact List.isChain_cons_cons.mpr ⟨hzw.symm, hLch⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hw_in
    have hidx_ne0 : idx ≠ 0 := by
      intro h0; subst h0; simp at hidx_eq; exact G.loopless.irrefl z (hidx_eq ▸ hzw)
    have hidx_ne1 : idx ≠ 1 := by
      intro h1; subst h1
      cases rest with
      | nil => simp at hidx_lt
      | cons y r' => simp at hidx_eq; exact hw_ne1 y r' rfl hidx_eq.symm
    have ht3 : 3 ≤ idx + 1 := by omega
    refine ⟨idx + 1, fun i : Fin (idx + 1) => (z :: rest)[i.val]'(by omega), ht3, ?_, ?_, ?_⟩
    · intro a b hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hLnd).mp hab)
    · intro i; exact hLmem _ (List.getElem_mem _)
    · intro i
      by_cases hlast : i.val = idx
      · simp only [hlast, Nat.mod_self, hidx_eq, List.getElem_cons_zero]
        exact hzw.symm
      · simp only [Nat.mod_eq_of_lt (show i.val + 1 < idx + 1 by omega)]
        exact List.isChain_iff_getElem.mp hLch i.val (by omega)

private noncomputable def cfgCompOf {r J q B : ℕ} (π : CfgPerm r J q B)
    (x : CfgVert r J q B) : Finset (CfgVert r J q B) :=
  Finset.univ.filter fun y => (cfgGraph π).Reachable x y

private lemma cfgCompOf_eq_iff {r J q B : ℕ} (π : CfgPerm r J q B)
    (x y : CfgVert r J q B) : cfgCompOf π x = cfgCompOf π y ↔ (cfgGraph π).Reachable x y := by
  constructor
  · intro h
    have hy : y ∈ cfgCompOf π y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩
    rw [← h] at hy
    exact (Finset.mem_filter.mp hy).2
  · intro h
    ext z; simp only [cfgCompOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩

private noncomputable def cfgComps {r J q B : ℕ} (π : CfgPerm r J q B) :
    Finset (Finset (CfgVert r J q B)) :=
  Finset.univ.image (cfgCompOf π)

private lemma cfg_numComp_mul_B_le {r J q B : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B) (π : CfgPerm r J q B) :
    (cfgComps π).card * B ≤ r * B * q := by
  let S : Finset (CfgVert r J q B) → Finset (Fin (r * B * q)) := fun c =>
    Finset.univ.filter fun v : Fin (r * B * q) => Sum.inl v ∈ c
  have hgeB : ∀ c ∈ cfgComps π, B ≤ (S c).card := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨x, _, rfl⟩
    have hv₀ : ∃ v : Fin (r * B * q), (cfgGraph π).Reachable x (Sum.inl v) := by
      rcases x with v | (⟨i, a⟩ | ⟨j, b⟩)
      · exact ⟨v, .refl _⟩
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [cfg_card_pNbrs hB π i a]; omega)
        exact ⟨v, SimpleGraph.Adj.reachable (Finset.mem_filter.mp hv).2⟩
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [cfg_card_wNbrs hr π j b]; omega)
        exact ⟨v, SimpleGraph.Adj.reachable (Finset.mem_filter.mp hv).2⟩
    rcases hv₀ with ⟨v, hv⟩
    let i0 : Fin r := ⟨0, hr⟩
    let a := cfgPOwner (π (Sum.inl i0) v)
    refine (cfg_card_pNbrs hB π i0 a).symm.trans_le (Finset.card_le_card fun v' hv' => ?_)
    simp only [S, cfgCompOf, Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : (cfgGraph π).Adj (Sum.inl v') (Sum.inr (Sum.inl (i0, a))) := (Finset.mem_filter.mp hv').2
    have h2 : (cfgGraph π).Adj (Sum.inl v) (Sum.inr (Sum.inl (i0, a))) := rfl
    exact hv.trans (h2.reachable.trans h1.symm.reachable)
  calc (cfgComps π).card * B
      = ∑ _c ∈ cfgComps π, B := by simp
    _ ≤ ∑ c ∈ cfgComps π, (S c).card := Finset.sum_le_sum hgeB
    _ = ((cfgComps π).biUnion S).card := (Finset.card_biUnion fun c₁ hc₁ c₂ hc₂ hne => by
          rcases Finset.mem_image.mp hc₁ with ⟨x₁, _, rfl⟩
          rcases Finset.mem_image.mp hc₂ with ⟨x₂, _, rfl⟩
          simp only [Function.onFun, Finset.disjoint_left, S, cfgCompOf, Finset.mem_filter,
            Finset.mem_univ, true_and]
          intro v h1 h2
          exact hne ((cfgCompOf_eq_iff π x₁ x₂).mpr (h1.trans h2.symm))).symm
    _ ≤ (Finset.univ : Finset (Fin (r * B * q))).card := Finset.card_le_univ _
    _ = r * B * q := Fintype.card_fin _

private lemma walk_of_inj {V : Type*} {G : SimpleGraph V} {t : ℕ}
    (f : Fin t → V) (hf_adj : ∀ i : ℕ, (hi : i + 1 < t) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (n : ℕ) (hn : n < t) :
    ∃ p : G.Walk (f ⟨0, by omega⟩) (f ⟨n, hn⟩),
      p.support = (List.finRange (n + 1)).map (fun i => f ⟨i.val, by omega⟩) ∧
      ∀ e ∈ p.edges, ∃ i : ℕ, ∃ _hi : i + 1 ≤ n, e = s(f ⟨i, by omega⟩, f ⟨i + 1, by omega⟩) := by
  induction n with
  | zero =>
    refine ⟨.nil, ?_, by simp⟩
    simp [List.finRange_succ]
  | succ m ih =>
    obtain ⟨q, hq_supp, hq_edges⟩ := ih (by omega)
    refine ⟨q.concat (hf_adj m hn), ?_, fun e he => ?_⟩
    · rw [SimpleGraph.Walk.support_concat, hq_supp]
      conv_rhs => rw [List.finRange_succ_last]
      simp only [List.map_append, List.map_map, List.map_singleton, Function.comp_def,
        Fin.val_castSucc, Fin.val_last]
    · rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
      rcases he with heq | rfl
      · rcases hq_edges e heq with ⟨i, hi, rfl⟩; exact ⟨i, by omega, rfl⟩
      · exact ⟨m, le_rfl, rfl⟩

private lemma walk_no_edge_of_inj {V : Type*} {G : SimpleGraph V} {t : ℕ} (ht3 : 3 ≤ t)
    (f : Fin t → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : ℕ, (hi : i + 1 < t) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) :
    ∃ p : G.Walk (f ⟨0, by omega⟩) (f ⟨t - 1, by omega⟩),
      p.IsPath ∧ p.length = t - 1 ∧ s(f ⟨0, by omega⟩, f ⟨t - 1, by omega⟩) ∉ p.edges := by
  obtain ⟨p, hp_supp, hp_edges⟩ := walk_of_inj f hf_adj (t - 1) (by omega)
  have hpath : p.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hp_supp]
    exact (List.nodup_finRange _).map fun a b hab =>
      Fin.ext (by have := congrArg Fin.val (hf_inj hab); exact this)
  have hlen : p.length = t - 1 := by
    have := congrArg List.length hp_supp
    rw [SimpleGraph.Walk.length_support, List.length_map, List.length_finRange] at this
    omega
  refine ⟨p, hpath, hlen, fun hmem => ?_⟩
  rcases hp_edges _ hmem with ⟨i, hi, heq⟩
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := congrArg Fin.val (hf_inj h1); have := congrArg Fin.val (hf_inj h2); dsimp at *; omega
  · have := congrArg Fin.val (hf_inj h1); dsimp at *; omega

private lemma find_nonbridge_p0_edge {r J q B : ℕ} (hr : 2 ≤ r) (hB : 2 ≤ B)
    (π : CfgPerm r J q B) (x : CfgVert r J q B) :
    ∃ v : Fin (r * B * q),
      (cfgGraph π).Reachable x (Sum.inl v) ∧
      ∃ p : (cfgGraph π).Walk (Sum.inl v) (Sum.inr (cfgGroupNbr π (Sum.inl ⟨0, by omega⟩) v)),
        s(Sum.inl v, Sum.inr (cfgGroupNbr π (Sum.inl ⟨0, by omega⟩) v)) ∉ p.edges := by
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let isP01 : CfgOuter r J q B → Prop
    | Sum.inl (i, _) => i = i0 ∨ i = i1
    | Sum.inr _ => False
  let G12 : SimpleGraph (CfgVert r J q B) :=
    { Adj := fun a b =>
        match a, b with
        | Sum.inl v, Sum.inr u => cfgAdjRel π v u ∧ isP01 u
        | Sum.inr u, Sum.inl v => cfgAdjRel π v u ∧ isP01 u
        | _, _ => False
      symm := ⟨by rintro (v | u) (v' | u') h <;> exact h⟩
      loopless := ⟨by rintro (v | u) h <;> exact h⟩ }
  have hG12_le : ∀ {a b}, G12.Adj a b → (cfgGraph π).Adj a b := by
    rintro (v | u) (v' | u') h
    · exact h.elim
    · exact h.1
    · exact h.1
    · exact h.elim
  have hG12_reach : ∀ {a b}, G12.Reachable a b → (cfgGraph π).Reachable a b := by
    rintro a b ⟨p⟩; exact ⟨p.map ⟨id, hG12_le⟩⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin (r * B * q), (cfgGraph π).Reachable x (Sum.inl v) := by
    rcases x with v | (⟨i, a⟩ | ⟨j, b⟩)
    · exact ⟨v, .refl _⟩
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [cfg_card_pNbrs (by omega) π i a]; omega)
      exact ⟨v, SimpleGraph.Adj.reachable (Finset.mem_filter.mp hv).2⟩
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [cfg_card_wNbrs (by omega) π j b]; omega)
      exact ⟨v, SimpleGraph.Adj.reachable (Finset.mem_filter.mp hv).2⟩
  let T : Finset (CfgVert r J q B) :=
    Finset.univ.filter fun y => G12.Reachable (Sum.inl v₀) y
  have hT_deg : ∀ y ∈ T, 2 ≤ (T.filter fun z => G12.Adj y z).card := by
    intro y hy
    have hry : G12.Reachable (Sum.inl v₀) y := (Finset.mem_filter.mp hy).2
    rcases y with v | (⟨i, a⟩ | ⟨j, b⟩)
    · let z0 : CfgVert r J q B := Sum.inr (Sum.inl (i0, cfgPOwner (π (Sum.inl i0) v)))
      let z1 : CfgVert r J q B := Sum.inr (Sum.inl (i1, cfgPOwner (π (Sum.inl i1) v)))
      have hne : z0 ≠ z1 := fun h => hi01 (by simp [z0, z1] at h; exact h.1)
      have ha0 : G12.Adj (Sum.inl v) z0 := ⟨rfl, Or.inl rfl⟩
      have ha1 : G12.Adj (Sum.inl v) z1 := ⟨rfl, Or.inr rfl⟩
      rw [← Finset.card_pair hne]
      refine Finset.card_le_card fun z hz => ?_
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry.trans ha0.reachable⟩, ha0⟩
      · rw [Finset.mem_singleton.mp hz']
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry.trans ha1.reachable⟩, ha1⟩
    · have hi : i = i0 ∨ i = i1 := by
        rcases hry with ⟨p⟩
        cases hrp : p.reverse with
        | @cons _ z _ had _ => cases z with | inl _ => exact had.2 | inr _ => exact had.elim
      have hsub : ((Finset.univ.filter fun v : Fin (r * B * q) => cfgPOwner (π (Sum.inl i) v) = a).image
          (Sum.inl : Fin (r * B * q) → CfgVert r J q B)) ⊆
          T.filter fun z => G12.Adj (Sum.inr (Sum.inl (i, a))) z := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨v, hv, rfl⟩
        have had : G12.Adj (Sum.inr (Sum.inl (i, a))) (Sum.inl v) := ⟨(Finset.mem_filter.mp hv).2, hi⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hry.trans had.reachable⟩, had⟩
      calc 2 ≤ B := hB
        _ = _ := (cfg_card_pNbrs (by omega) π i a).symm
        _ = _ := (Finset.card_image_of_injective _ Sum.inl_injective).symm
        _ ≤ _ := Finset.card_le_card hsub
    · exfalso
      rcases hry with ⟨p⟩
      cases hrp : p.reverse with
      | @cons _ z _ had _ =>
        cases z with | inl _ => exact had.2 | inr _ => exact had.elim
  obtain ⟨t, w, ht3, hw_inj, hwT, hw_adj⟩ :=
    exists_cycle_of_minDeg_two G12 T ⟨Sum.inl v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .refl _⟩⟩ hT_deg
  have ht0 : 0 < t := by omega
  obtain ⟨k₀, v, hwk₀⟩ : ∃ k₀ : Fin t, ∃ v : Fin (r * B * q), w k₀ = Sum.inl v := by
    have had := hw_adj ⟨0, ht0⟩
    cases h0 : w ⟨0, ht0⟩ with
    | inl v => exact ⟨⟨0, ht0⟩, v, h0⟩
    | inr u =>
      cases h1 : w ⟨1 % t, Nat.mod_lt _ ht0⟩ with
      | inl v => exact ⟨⟨1 % t, Nat.mod_lt _ ht0⟩, v, h1⟩
      | inr u' => simp [G12, h0, h1] at had
  let k_next : Fin t := ⟨(k₀.val + 1) % t, Nat.mod_lt _ ht0⟩
  let k_prev : Fin t := ⟨(k₀.val + t - 1) % t, Nat.mod_lt _ ht0⟩
  have hk_np : k_next ≠ k_prev := by
    intro h
    have hv : (k₀.val + 1) % t = (k₀.val + (t - 1)) % t := by
      have := congrArg Fin.val h; dsimp [k_next, k_prev] at this
      rwa [show k₀.val + t - 1 = k₀.val + (t - 1) by omega] at this
    have heq := add_mod_inj (show 1 < t by omega) (show t - 1 < t by omega) hv
    omega
  have had_next : G12.Adj (Sum.inl v) (w k_next) := by simpa [hwk₀] using hw_adj k₀
  have had_prev : G12.Adj (Sum.inl v) (w k_prev) := by
    have h := hw_adj k_prev
    have hnxt : (⟨((k₀.val + t - 1) % t + 1) % t, Nat.mod_lt _ ht0⟩ : Fin t) = k₀ := by
      ext; dsimp
      by_cases h0 : k₀.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (show t - 1 < t by omega), Nat.sub_add_cancel ht0, Nat.mod_self]
      · rw [show k₀.val + t - 1 = (k₀.val - 1) + t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show k₀.val - 1 < t by omega), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k₀.isLt]
    simp only [k_prev] at h ⊢
    rw [hnxt, hwk₀] at h
    exact h.symm
  let u0 := cfgGroupNbr π (Sum.inl i0) v
  let u1 := cfgGroupNbr π (Sum.inl i1) v
  have hnbr_two : ∀ z, G12.Adj (Sum.inl v) z → z = Sum.inr u0 ∨ z = Sum.inr u1 := by
    rintro (v' | (⟨i, a⟩ | ⟨j, b⟩)) had
    · exact had.elim
    · rcases had.2 with rfl | rfl
      · left; simp [u0, cfgGroupNbr] at had ⊢; exact had.1.symm
      · right; simp [u1, cfgGroupNbr] at had ⊢; exact had.1.symm
    · exact had.2.elim
  have hu0_hit : w k_next = Sum.inr u0 ∨ w k_prev = Sum.inr u0 := by
    rcases hnbr_two _ had_next with h | h
    · exact Or.inl h
    · rcases hnbr_two _ had_prev with h' | h'
      · exact Or.inr h'
      · exact absurd (hw_inj (h.trans h'.symm)) hk_np
  refine ⟨v, hv₀.trans (by simpa [hwk₀] using hG12_reach (Finset.mem_filter.mp (hwT k₀)).2), ?_⟩
  let buildDetour : ∀ (f : Fin t → CfgVert r J q B), Function.Injective f →
      (∀ i : ℕ, (hi : i + 1 < t) → (cfgGraph π).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) →
      f ⟨0, ht0⟩ = Sum.inl v → f ⟨t - 1, by omega⟩ = Sum.inr u0 →
      ∃ p : (cfgGraph π).Walk (Sum.inl v) (Sum.inr u0), s(Sum.inl v, Sum.inr u0) ∉ p.edges := by
    intro f hf_inj hf_adj hf0 hf_last
    obtain ⟨p, _, _, hp⟩ := walk_no_edge_of_inj ht3 f hf_inj hf_adj
    refine ⟨p.copy hf0 hf_last, ?_⟩
    rw [SimpleGraph.Walk.edges_copy, ← hf0, ← hf_last]
    exact hp
  rcases hu0_hit with hnext | hprev
  · exact buildDetour (fun i => w ⟨(k₀.val + t - i.val) % t, Nat.mod_lt _ ht0⟩)
      (fun a b hab => by
        have h := congrArg Fin.val (hw_inj hab); dsimp at h
        exact Fin.ext (sub_mod_inj a.isLt b.isLt h))
      (fun i hi => by
        have h := hG12_le (hw_adj ⟨(k₀.val + t - (i + 1)) % t, Nat.mod_lt _ ht0⟩)
        have hnxt : (⟨((k₀.val + t - (i + 1)) % t + 1) % t, Nat.mod_lt _ ht0⟩ : Fin t) =
            ⟨(k₀.val + t - i) % t, Nat.mod_lt _ ht0⟩ := by
          ext; dsimp; rw [Nat.mod_add_mod, show k₀.val + t - (i + 1) + 1 = k₀.val + t - i by omega]
        rw [hnxt] at h; exact h.symm)
      (by simp [Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt, hwk₀])
      (by
        have : (k₀.val + t - (t - 1)) % t = k_next.val := by
          simp only [k_next, show k₀.val + t - (t - 1) = k₀.val + 1 by omega]
        simpa [this] using hnext)
  · exact buildDetour (fun i => w ⟨(k₀.val + i.val) % t, Nat.mod_lt _ ht0⟩)
      (fun a b hab => by
        have h := congrArg Fin.val (hw_inj hab); dsimp at h
        exact Fin.ext (add_mod_inj a.isLt b.isLt h))
      (fun i hi => by
        have h := hG12_le (hw_adj ⟨(k₀.val + i) % t, Nat.mod_lt _ ht0⟩)
        have hnxt : (⟨((k₀.val + i) % t + 1) % t, Nat.mod_lt _ ht0⟩ : Fin t) =
            ⟨(k₀.val + (i + 1)) % t, Nat.mod_lt _ ht0⟩ := by
          ext; dsimp; rw [Nat.mod_add_mod, Nat.add_assoc]
        rw [hnxt] at h; exact h)
      (by simp [Nat.mod_eq_of_lt k₀.isLt, hwk₀])
      (by
        have : (k₀.val + (t - 1)) % t = k_prev.val := by
          simp only [k_prev, show k₀.val + (t - 1) = k₀.val + t - 1 by omega]
        simpa [this] using hprev)

private lemma merge_components {r J q B d k : ℕ}
    (hr : 2 ≤ r) (hB : r ≤ B) (hq : 1 ≤ q) (hd : 6 ≤ d)
    (π : CfgPerm r J q B)
    (hgirth : GirthAtLeast (cfgGraph π) d) :
    ∃ π₂ : CfgPerm r J q B,
      (cfgGraph π₂).Connected ∧
      GirthAtLeast (cfgGraph π₂) d ∧
      (∀ j : Fin J, π₂ (Sum.inr j) = π (Sum.inr j)) ∧
      (∀ a f, cfgProp1Sum (k := k) π₂ a f ≤
        cfgProp1Sum π a f + 2 * (k + 1 : ℝ) * ((r * q : ℕ) : ℝ)) := by
  have hcomp_bound : (cfgComps π).card - 1 ≤ r * q := by
    have hmul := cfg_numComp_mul_B_le (by omega) (by omega) π
    have hBpos : 0 < B := by omega
    have hdiv : (cfgComps π).card ≤ r * q := by nlinarith
    omega
  suffices h : ∀ n : ℕ, ∀ π : CfgPerm r J q B,
      (cfgComps π).card - 1 ≤ n →
      GirthAtLeast (cfgGraph π) d →
      ∃ π₂ : CfgPerm r J q B,
        (cfgGraph π₂).Connected ∧
        GirthAtLeast (cfgGraph π₂) d ∧
        (∀ j : Fin J, π₂ (Sum.inr j) = π (Sum.inr j)) ∧
        (∀ a f, cfgProp1Sum (k := k) π₂ a f ≤
          cfgProp1Sum π a f + 2 * (k + 1 : ℝ) * (n : ℝ)) by
    exact h (r * q) π hcomp_bound hgirth
  have hne : Nonempty (CfgVert r J q B) := ⟨Sum.inl ⟨0, by nlinarith⟩⟩
  intro n
  induction n with
  | zero =>
    intro π hle hg
    have hle1 : (cfgComps π).card ≤ 1 := by omega
    refine ⟨π, SimpleGraph.Connected.mk fun a b => ?_, hg, fun _ => rfl, fun _ _ => by simp⟩
    exact (cfgCompOf_eq_iff π a b).mp (Finset.card_le_one.mp hle1
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  | succ m ih =>
    intro π hle hg
    by_cases h1 : (cfgComps π).card ≤ 1
    · obtain ⟨π₂, hc, hg', hw, hp1⟩ := ih π (by omega) hg
      refine ⟨π₂, hc, hg', hw, fun a f => ?_⟩
      have := hp1 a f; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    obtain ⟨c₁, hc₁_mem, c₂, hc₂_mem, hc_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (cfgComps π).card)
    rcases Finset.mem_image.mp hc₁_mem with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hc₂_mem with ⟨x₂, _, rfl⟩
    let g : CfgGrp r J := Sum.inl ⟨0, by omega⟩
    obtain ⟨v₁, hv₁_r, d₁, hd₁⟩ := find_nonbridge_p0_edge hr (by omega) π x₁
    obtain ⟨v₂, hv₂_r, d₂, hd₂⟩ := find_nonbridge_p0_edge hr (by omega) π x₂
    let u₁ := cfgGroupNbr π g v₁
    let u₂ := cfgGroupNbr π g v₂
    have had1 : (cfgGraph π).Adj (Sum.inl v₁) (Sum.inr u₁) :=
      (cfgAdjRel_iff_groupNbr π v₁ u₁).mpr rfl
    have had2 : (cfgGraph π).Adj (Sum.inl v₂) (Sum.inr u₂) :=
      (cfgAdjRel_iff_groupNbr π v₂ u₂).mpr rfl
    have hno_reach : ∀ a b : CfgVert r J q B,
        (a = Sum.inl v₁ ∨ a = Sum.inr u₁) → (b = Sum.inl v₂ ∨ b = Sum.inr u₂) →
        ¬ (cfgGraph π).Reachable a b := by
      intro a b ha hb hrab
      have ha1 : (cfgGraph π).Reachable (Sum.inl v₁) a := by
        rcases ha with rfl | rfl; exact .refl _; exact had1.reachable
      have hb2 : (cfgGraph π).Reachable b (Sum.inl v₂) := by
        rcases hb with rfl | rfl; exact .refl _; exact had2.symm.reachable
      exact hc_ne ((cfgCompOf_eq_iff π x₁ x₂).mpr
        (hv₁_r.trans ((ha1.trans hrab).trans (hb2.trans hv₂_r.symm))))
    have hu_ne : u₁ ≠ u₂ := fun h => hno_reach (Sum.inr u₁) (Sum.inr u₂) (Or.inr rfl) (Or.inr rfl)
      (by rw [h])
    let π' := cfgSwitch π g v₁ v₂
    have hno_sc : ∀ c : SCTuple r J q B d, ¬ IsActiveSC π c := by
      intro c hc
      obtain ⟨w, hw_inj, hw_adj, _, _, _⟩ := inj_cycle_of_activeSC hc
      have ht2 := hc.1; have htd := hc.2.1; have h2t : 0 < 2 * c.1.val := by omega
      obtain ⟨p, hp_path, hp_len, hp_edge⟩ := walk_no_edge_of_inj (by omega) w hw_inj fun i hi => by
        simpa [finNext, Nat.mod_eq_of_lt hi] using hw_adj ⟨i, by omega⟩
      have hclose : (cfgGraph π).Adj (w ⟨2 * c.1.val - 1, by omega⟩) (w ⟨0, h2t⟩) := by
        simpa [finNext, show 2 * c.1.val - 1 + 1 = 2 * c.1.val by omega] using
          hw_adj ⟨2 * c.1.val - 1, by omega⟩
      have hcyc : (SimpleGraph.Walk.cons hclose p).IsCycle :=
        ⟨⟨by rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
             exact ⟨by rwa [Sym2.eq_swap], hp_path.isTrail.edges_nodup⟩,
          fun h => by cases h⟩, by simpa using hp_path.support_nodup⟩
      have hge := hg _ hcyc
      simp only [SimpleGraph.Walk.length_cons, hp_len] at hge
      omega
    have hg' : GirthAtLeast (cfgGraph π') d := by
      refine girth_of_no_activeSC π' fun c hc' => ?_
      rcases switch_no_new_short_cycle π g v₁ v₂
          (fun a b ha hb p => absurd ⟨p⟩ (hno_reach a b ha hb)) hd c hc' with h | ⟨c₀, hc₀, _⟩
      · exact hno_sc c h
      · exact hno_sc c₀ hc₀
    have hlift_walk : ∀ {a b : CfgVert r J q B} (p : (cfgGraph π).Walk a b),
        s(Sum.inl v₁, Sum.inr u₁) ∉ p.edges → s(Sum.inl v₂, Sum.inr u₂) ∉ p.edges →
        (cfgGraph π').Reachable a b := by
      intro a b p h1e h2e
      induction p with
      | nil => exact .refl _
      | @cons x y z had q ih =>
        simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at h1e h2e
        have had' : (cfgGraph π').Adj x y :=
          (cfgSwitch_graph_adj π g v₁ v₂ hu_ne x y).mpr (Or.inl ⟨had, Ne.symm h1e.1, Ne.symm h2e.1⟩)
        exact had'.reachable.trans (ih h1e.2 h2e.2)
    have hd1_r : (cfgGraph π').Reachable (Sum.inl v₁) (Sum.inr u₁) :=
      hlift_walk d₁ hd₁ fun hmem =>
        hno_reach (Sum.inl v₁) (Sum.inl v₂) (Or.inl rfl) (Or.inl rfl)
          (d₁.takeUntil (Sum.inl v₂) (SimpleGraph.Walk.fst_mem_support_of_mem_edges d₁ hmem)).reachable
    have hd2_r : (cfgGraph π').Reachable (Sum.inl v₂) (Sum.inr u₂) :=
      hlift_walk d₂ (fun hmem =>
        hno_reach (Sum.inl v₁) (Sum.inl v₂) (Or.inl rfl) (Or.inl rfl)
          (d₂.takeUntil (Sum.inl v₁) (SimpleGraph.Walk.fst_mem_support_of_mem_edges d₂ hmem)).reachable.symm) hd₂
    have hreach_mono : ∀ {a b : CfgVert r J q B}, (cfgGraph π).Reachable a b → (cfgGraph π').Reachable a b := by
      rintro a b ⟨p⟩
      induction p with
      | nil => exact .refl _
      | @cons x y z had _ ih =>
        have hxy : (cfgGraph π').Reachable x y := by
          by_cases h1e : s(x, y) = s(Sum.inl v₁, Sum.inr u₁)
          · rcases Sym2.eq_iff.mp h1e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hd1_r
            · exact hd1_r.symm
          · by_cases h2e : s(x, y) = s(Sum.inl v₂, Sum.inr u₂)
            · rcases Sym2.eq_iff.mp h2e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hd2_r
              · exact hd2_r.symm
            · exact ((cfgSwitch_graph_adj π g v₁ v₂ hu_ne x y).mpr (Or.inl ⟨had, h1e, h2e⟩)).reachable
        exact hxy.trans ih
    let mapC : Finset (CfgVert r J q B) → Finset (CfgVert r J q B) := fun C =>
      Finset.univ.filter fun y => ∃ x ∈ C, (cfgGraph π').Reachable x y
    have hmapC_eq : ∀ a : CfgVert r J q B, mapC (cfgCompOf π a) = cfgCompOf π' a := by
      intro a; ext y
      simp only [mapC, cfgCompOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, hax, hxy⟩ => (hreach_mono hax).trans hxy, fun hay => ⟨a, .refl _, hay⟩⟩
    have hmerge : mapC (cfgCompOf π x₁) = mapC (cfgCompOf π x₂) := by
      rw [hmapC_eq x₁, hmapC_eq x₂, cfgCompOf_eq_iff]
      have had12 : (cfgGraph π').Adj (Sum.inl v₁) (Sum.inr u₂) :=
        (cfgSwitch_graph_adj π g v₁ v₂ hu_ne _ _).mpr (Or.inr (Or.inl rfl))
      exact (hreach_mono hv₁_r).trans (had12.reachable.trans (hd2_r.symm.trans (hreach_mono hv₂_r.symm)))
    have hcard_lt : (cfgComps π').card < (cfgComps π).card := by
      have hsub_img : cfgComps π' ⊆ ((cfgComps π).erase (cfgCompOf π x₂)).image mapC := by
        intro c' hc'
        rcases Finset.mem_image.mp hc' with ⟨a, _, rfl⟩
        rw [Finset.mem_image]
        by_cases hc : cfgCompOf π a = cfgCompOf π x₂
        · exact ⟨cfgCompOf π x₁, Finset.mem_erase.mpr ⟨hc_ne, hc₁_mem⟩,
            hmerge.trans ((congrArg mapC hc).symm.trans (hmapC_eq a))⟩
        · exact ⟨cfgCompOf π a, Finset.mem_erase.mpr ⟨hc, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩,
            hmapC_eq a⟩
      calc (cfgComps π').card
          ≤ (((cfgComps π).erase (cfgCompOf π x₂)).image mapC).card := Finset.card_le_card hsub_img
        _ ≤ ((cfgComps π).erase (cfgCompOf π x₂)).card := Finset.card_image_le
        _ < (cfgComps π).card := Finset.card_erase_lt_of_mem hc₂_mem
    obtain ⟨π₂, hc, hg2, hw2, hp1⟩ := ih π' (by omega) hg'
    refine ⟨π₂, hc, hg2, fun j => ?_, fun a f => ?_⟩
    · rw [hw2 j]; simp [π', cfgSwitch, g, Function.update_of_ne]
    · have hd := (abs_le.mp (cfgProp1Sum_switch_le π g v₁ v₂ a f)).2
      have := hp1 a f; push_cast; linarith

/-! #### Part 5c: Short-cycle expectation, Azuma concentration, and main lower-bound theorems -/

private lemma perm_prob_subset_targets {M B : ℕ} (S : Finset (Fin M)) (hSM : 2 * S.card ≤ M)
    (target : Fin M → Finset (Fin M)) (htarg : ∀ v ∈ S, (target v).card ≤ B) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ v ∈ S, σ v ∈ target v).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin M)) : ℝ) ≤
      (2 * (B : ℝ) / (M : ℝ)) ^ S.card := by
  by_cases hM : M = 0
  · subst hM
    have hS0 : S.card = 0 := by omega
    rw [hS0, pow_zero]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin M)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  set m := S.card
  let e : Fin m ≃ S := S.equivFin.symm
  let fe : Fin m ↪ Fin M := ⟨fun a => (e a).1, fun a b hab => e.injective (Subtype.ext hab)⟩
  let Gset : Finset (Fin m → Fin M) := Fintype.piFinset fun a => target (e a).1
  have hcov : (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ v ∈ S, σ v ∈ target v) ⊆
      Gset.biUnion fun g => Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (fe a) = g a := by
    intro σ hσ
    have hmem := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_biUnion.mpr ⟨fun a => σ (fe a), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩⟩
    exact Fintype.mem_piFinset.mpr fun a => hmem (e a).1 (e a).2
  have hfib : ∀ g : Fin m → Fin M,
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (fe a) = g a).card : ℝ) ≤
        (Fintype.card (Equiv.Perm (Fin M)) : ℝ) * (2 / (M : ℝ)) ^ m := by
    intro g
    by_cases hginj : Function.Injective g
    · have h := card_perm_fixing_emb fe ⟨g, hginj⟩
      have hdesc := descFactorial_ge_pow_half (M := M) (m := m) hSM
      have hr : ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (fe a) = g a).card : ℝ) *
          (M.descFactorial m : ℝ) = (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by exact_mod_cast h
      have hpos_half : (0 : ℝ) < ((M : ℝ) / 2) ^ m := by positivity
      have hmul : ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (fe a) = g a).card : ℝ) *
          ((M : ℝ) / 2) ^ m ≤ (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by
        calc _ ≤ ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (fe a) = g a).card : ℝ) *
                (M.descFactorial m : ℝ) := mul_le_mul_of_nonneg_left hdesc (Nat.cast_nonneg _)
          _ = _ := hr
      rw [show (2 / (M : ℝ)) ^ m = (((M : ℝ) / 2) ^ m)⁻¹ by rw [← inv_pow, inv_div],
        ← div_eq_mul_inv, le_div_iff₀ hpos_half]
      exact hmul
    · have hemp : (Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (fe a) = g a) = ∅ := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; apply hginj; intro a b hab
        exact fe.injective (σ.injective ((h a).trans (hab.trans (h b).symm)))
      rw [hemp]; simp; positivity
  have hGcard : (Gset.card : ℝ) ≤ (B : ℝ) ^ m := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc ∏ a : Fin m, ((target (e a).1).card : ℝ)
        ≤ ∏ _a : Fin m, (B : ℝ) :=
          prod_le_prod_nonneg Finset.univ (fun _ _ => Nat.cast_nonneg _)
            fun a _ => Nat.cast_le.mpr (htarg (e a).1 (e a).2)
      _ = (B : ℝ) ^ m := by simp
  rw [div_le_iff₀ hcard_pos]
  calc ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ v ∈ S, σ v ∈ target v).card : ℝ)
      ≤ ∑ g ∈ Gset, ((Finset.univ.filter fun σ : Equiv.Perm (Fin M) => ∀ a : Fin m, σ (fe a) = g a).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ Gset, (Fintype.card (Equiv.Perm (Fin M)) : ℝ) * (2 / (M : ℝ)) ^ m :=
        Finset.sum_le_sum fun g _ => hfib g
    _ = (Gset.card : ℝ) * ((Fintype.card (Equiv.Perm (Fin M)) : ℝ) * (2 / (M : ℝ)) ^ m) := by simp
    _ ≤ (B : ℝ) ^ m * ((Fintype.card (Equiv.Perm (Fin M)) : ℝ) * (2 / (M : ℝ)) ^ m) := by gcongr
    _ = (2 * (B : ℝ) / (M : ℝ)) ^ m * (Fintype.card (Equiv.Perm (Fin M)) : ℝ) := by
        rw [show 2 * (B : ℝ) / (M : ℝ) = (B : ℝ) * (2 / (M : ℝ)) by ring, mul_pow]; ring

private lemma cfg_slot_card_le {r J q B : ℕ} (hr : 1 ≤ r) (hB : r ≤ B) (u : CfgOuter r J q B) :
    (Finset.univ.filter fun s : Fin (r * B * q) =>
      match u with
      | Sum.inl (_, x) => cfgPOwner s = x
      | Sum.inr (_, y) => cfgWOwner s = y).card ≤ B := by
  let eP : Fin (r * B * q) ≃ Fin (B * (r * q)) := finCongr (by ring)
  let eW : Fin (r * B * q) ≃ Fin (r * (B * q)) := finCongr (by ring)
  rcases u with ⟨i, x⟩ | ⟨j, y⟩
  · have h : (Finset.univ.filter fun s : Fin (r * B * q) => cfgPOwner s = x).card =
        (Finset.univ.filter fun s : Fin (B * (r * q)) => s.val / B = x.val).card :=
      Finset.card_bij (fun s _ => eP s)
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [eP, cfgPOwner, Fin.ext_iff] using (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h => eP.injective h)
        (fun s hs => ⟨eP.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.ext (by simpa [eP, cfgPOwner] using (Finset.mem_filter.mp hs).2)⟩, eP.apply_symm_apply s⟩)
    exact ((congrArg Finset.card (by ext s; simp only [Finset.mem_filter])).trans (h.trans (card_div_eq_fin (by omega) x))).le
  · have h : (Finset.univ.filter fun s : Fin (r * B * q) => cfgWOwner s = y).card =
        (Finset.univ.filter fun s : Fin (r * (B * q)) => s.val / r = y.val).card :=
      Finset.card_bij (fun s _ => eW s)
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [eW, cfgWOwner, Fin.ext_iff] using (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h => eW.injective h)
        (fun s hs => ⟨eW.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.ext (by simpa [eW, cfgWOwner] using (Finset.mem_filter.mp hs).2)⟩, eW.apply_symm_apply s⟩)
    exact ((congrArg Finset.card (by ext s; simp only [Finset.mem_filter])).trans (h.trans (card_div_eq_fin hr y))).trans_le hB

private lemma cfg_sc_prob_one {r J q B d : ℕ} (hr : 1 ≤ r) (hB : r ≤ B)
    (hM : 4 * d ≤ r * B * q) (c : SCTuple r J q B d) :
    ((Finset.univ.filter fun π : CfgPerm r J q B => IsActiveSC π c).card : ℝ) /
      (Fintype.card (CfgPerm r J q B) : ℝ) ≤
      if 2 ≤ c.1.val ∧ 2 * c.1.val < d then (2 * (B : ℝ) / ((r * B * q : ℕ) : ℝ)) ^ (2 * c.1.val) else 0 := by
  by_cases hcond : 2 ≤ c.1.val ∧ 2 * c.1.val < d ∧ Function.Injective c.2.1 ∧ Function.Injective c.2.2
  · rcases hcond with ⟨ht2, htd, hvinj, huinj⟩
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨ht2, htd⟩ h]
    set t := c.1.val
    have ht0 : 0 < t := by omega
    let endV : Fin t × Bool → Fin (r * B * q) := fun e => if e.2 then c.2.1 (finNext ht0 e.1) else c.2.1 e.1
    let key : Fin t × Bool → CfgGrp r J × Fin (r * B * q) := fun e => (cfgOuterGrp (c.2.2 e.1), endV e)
    by_cases hkinj : Function.Injective key
    · let Sg : CfgGrp r J → Finset (Fin (r * B * q)) := fun g =>
        (Finset.univ.filter fun e : Fin t × Bool => cfgOuterGrp (c.2.2 e.1) = g).image endV
      let slots : CfgOuter r J q B → Finset (Fin (r * B * q)) := fun u =>
        Finset.univ.filter fun s : Fin (r * B * q) =>
          match u with
          | Sum.inl (_, x) => cfgPOwner s = x
          | Sum.inr (_, y) => cfgWOwner s = y
      let targ : CfgGrp r J → Fin (r * B * q) → Finset (Fin (r * B * q)) := fun g v =>
        if h : ∃ e : Fin t × Bool, key e = (g, v) then slots (c.2.2 (Classical.choose h).1) else ∅
      have hcard_sum : ∑ g : CfgGrp r J, (Sg g).card = 2 * t := by
        have hSg_eq : ∀ g : CfgGrp r J, (Sg g).card =
            (Finset.univ.filter fun e : Fin t × Bool => cfgOuterGrp (c.2.2 e.1) = g).card := by
          intro g
          refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
          exact hkinj (Prod.ext ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) heq)
        simp_rw [hSg_eq]
        rw [← Finset.card_biUnion]
        · have huniv : Finset.univ.biUnion (fun g : CfgGrp r J =>
              Finset.univ.filter fun e : Fin t × Bool => cfgOuterGrp (c.2.2 e.1) = g) = Finset.univ := by
            ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
              exists_eq']
          rw [huniv, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm]
        · intro g₁ _ g₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left]
          intro e h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hsub : (Finset.univ.filter fun π : CfgPerm r J q B => IsActiveSC π c) ⊆
          Fintype.piFinset fun g : CfgGrp r J =>
            Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) => ∀ v ∈ Sg g, σ v ∈ targ g v := by
        intro π hπ
        have he := (Finset.mem_filter.mp hπ).2.2.2.2.2
        refine Fintype.mem_piFinset.mpr fun g => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
        rcases Finset.mem_image.mp hv with ⟨e, he_mem, rfl⟩
        have hke : key e = (g, endV e) := Prod.ext (Finset.mem_filter.mp he_mem).2 rfl
        have hex : ∃ e' : Fin t × Bool, key e' = (g, endV e) := ⟨e, hke⟩
        have hce : Classical.choose hex = e := hkinj ((Classical.choose_spec hex).trans hke.symm)
        simp only [targ, hex, ↓reduceDIte, hce]
        have had : cfgAdjRel π (endV e) (c.2.2 e.1) := by
          rcases e with ⟨i, b⟩; cases b
          · exact (he i).1
          · exact (he i).2
        have hgrp : cfgOuterGrp (c.2.2 e.1) = g := (Finset.mem_filter.mp he_mem).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        cases hu : c.2.2 e.1 with
        | inl p =>
          rw [hu] at had hgrp; simp only [cfgOuterGrp] at hgrp; subst hgrp; exact had
        | inr w =>
          rw [hu] at had hgrp; simp only [cfgOuterGrp] at hgrp; subst hgrp; exact had
      have hden_eq : (Fintype.card (CfgPerm r J q B) : ℝ) =
          ∏ _g : CfgGrp r J, (Fintype.card (Equiv.Perm (Fin (r * B * q))) : ℝ) := by
        simp [CfgPerm]
      calc ((Finset.univ.filter fun π : CfgPerm r J q B => IsActiveSC π c).card : ℝ) /
            (Fintype.card (CfgPerm r J q B) : ℝ)
          ≤ ((∏ g : CfgGrp r J, (Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) =>
                ∀ v ∈ Sg g, σ v ∈ targ g v).card : ℕ) : ℝ) /
              (Fintype.card (CfgPerm r J q B) : ℝ) := by
            gcongr; exact (Finset.card_le_card hsub).trans_eq (Fintype.card_piFinset _)
        _ = ∏ g : CfgGrp r J, (((Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) =>
                ∀ v ∈ Sg g, σ v ∈ targ g v).card : ℝ) /
              (Fintype.card (Equiv.Perm (Fin (r * B * q))) : ℝ)) := by
            rw [Nat.cast_prod, hden_eq, Finset.prod_div_distrib]
        _ ≤ ∏ g : CfgGrp r J, (2 * (B : ℝ) / ((r * B * q : ℕ) : ℝ)) ^ (Sg g).card := by
            refine prod_le_prod_nonneg Finset.univ (fun _ _ => by positivity) fun g _ => ?_
            have hgle : (Sg g).card ≤ 2 * t := by
              rw [← hcard_sum]; exact Finset.single_le_sum (f := fun g => (Sg g).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
            refine perm_prob_subset_targets (Sg g) (by omega) (targ g) fun v hv => ?_
            rcases Finset.mem_image.mp hv with ⟨e, he_mem, rfl⟩
            have hex : ∃ e' : Fin t × Bool, key e' = (g, endV e) :=
              ⟨e, Prod.ext (Finset.mem_filter.mp he_mem).2 rfl⟩
            simp only [targ, hex, ↓reduceDIte]
            exact cfg_slot_card_le hr hB _
        _ = (2 * (B : ℝ) / ((r * B * q : ℕ) : ℝ)) ^ (2 * t) := by
            rw [Finset.prod_pow_eq_pow_sum, hcard_sum]
    · have hemp : (Finset.univ.filter fun π : CfgPerm r J q B => IsActiveSC π c) = ∅ := by
        ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hπ
        apply hkinj
        rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hkeq
        have hg : cfgOuterGrp (c.2.2 i₁) = cfgOuterGrp (c.2.2 i₂) := congrArg Prod.fst hkeq
        have hv : endV (i₁, b₁) = endV (i₂, b₂) := congrArg Prod.snd hkeq
        have ha1 : cfgAdjRel π (endV (i₁, b₁)) (c.2.2 i₁) := by
          cases b₁ <;> [exact (hπ.2.2.2.2 i₁).1; exact (hπ.2.2.2.2 i₁).2]
        have ha2 : cfgAdjRel π (endV (i₂, b₂)) (c.2.2 i₂) := by
          cases b₂ <;> [exact (hπ.2.2.2.2 i₂).1; exact (hπ.2.2.2.2 i₂).2]
        rw [cfgAdjRel_iff_groupNbr] at ha1 ha2
        have hu_eq : c.2.2 i₁ = c.2.2 i₂ := by rw [← ha1, ← ha2, hg, hv]
        have hi_eq : i₁ = i₂ := huinj hu_eq
        subst hi_eq
        have hb_eq : b₁ = b₂ := by
          cases b₁ <;> cases b₂
          · rfl
          · dsimp [endV] at hv; have h0 := congrArg Fin.val (hvinj hv); dsimp [finNext] at h0
            by_cases hl : i₁.val + 1 = t
            · rw [hl, Nat.mod_self] at h0; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
          · dsimp [endV] at hv; have h0 := congrArg Fin.val (hvinj hv); dsimp [finNext] at h0
            by_cases hl : i₁.val + 1 = t
            · rw [hl, Nat.mod_self] at h0; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
          · rfl
        rw [hb_eq]
      rw [hemp]; simp; positivity
  · have hemp : (Finset.univ.filter fun π : CfgPerm r J q B => IsActiveSC π c) = ∅ := by
      ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; exact hcond ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [hemp]; simp; split_ifs <;> positivity

private lemma cfg_sc_mean_le {r J q B d : ℕ} (hr : 1 ≤ r) (hB : r ≤ B)
    (hM : 4 * d ≤ r * B * q) :
    meanUniv (fun π : CfgPerm r J q B => (scCount (d := d) π : ℝ)) ≤
      ((8 * (r + J) * B ^ 2 + 2 : ℕ) : ℝ) ^ d := by
  have hswap : meanUniv (fun π : CfgPerm r J q B => (scCount (d := d) π : ℝ)) =
      ∑ c : SCTuple r J q B d,
        ((Finset.univ.filter fun π : CfgPerm r J q B => IsActiveSC π c).card : ℝ) /
          (Fintype.card (CfgPerm r J q B) : ℝ) := by
    simp only [meanUniv, scCount, Finset.card_filter, Nat.cast_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [hswap]
  have houter : (Fintype.card (CfgOuter r J q B) : ℝ) ≤ ((r + J : ℕ) : ℝ) * ((r * B * q : ℕ) : ℝ) := by
    have h1 : Fintype.card (CfgOuter r J q B) ≤ (r + J) * (r * B * q) := by
      simp only [CfgOuter, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have ha : r * (r * q) ≤ r * (r * B * q) :=
        Nat.mul_le_mul_left r (Nat.mul_le_mul_right q (Nat.le_mul_of_pos_right r (by omega)))
      have hb : J * (B * q) ≤ J * (r * B * q) :=
        Nat.mul_le_mul_left J (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hr)
      linarith [Nat.add_mul r J (r * B * q)]
    exact_mod_cast h1
  set K₀ : ℝ := ((8 * (r + J) * B ^ 2 + 2 : ℕ) : ℝ)
  have hK₀_ge2 : (2 : ℝ) ≤ K₀ := by
    simp only [K₀]; exact_mod_cast show 2 ≤ 8 * (r + J) * B ^ 2 + 2 by omega
  calc _ ≤ ∑ t : Fin d, ∑ _p : (Fin t.val → Fin (r * B * q)) × (Fin t.val → CfgOuter r J q B),
          (if 2 ≤ t.val ∧ 2 * t.val < d then (2 * (B : ℝ) / ((r * B * q : ℕ) : ℝ)) ^ (2 * t.val) else 0) := by
        rw [Fintype.sum_sigma]
        exact Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun p _ => cfg_sc_prob_one hr hB hM ⟨t, p⟩
    _ ≤ ∑ _t : Fin d, ((4 * ((r + J : ℕ) : ℝ) * (B : ℝ) ^ 2 + 1)) ^ d := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        by_cases hc : 2 ≤ t.val ∧ 2 * t.val < d
        · rw [ite_eq_left_iff.mpr fun h => absurd hc h]
          have hMpos : (0 : ℝ) < ((r * B * q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hcard : (Fintype.card ((Fin t.val → Fin (r * B * q)) × (Fin t.val → CfgOuter r J q B)) : ℝ) ≤
              (((r + J : ℕ) : ℝ) * ((r * B * q : ℕ) : ℝ) ^ 2) ^ t.val := by
            rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
            refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) houter _)
              (by positivity)).trans_eq ?_
            rw [← mul_pow]; congr 1; ring
          calc _ ≤ (((r + J : ℕ) : ℝ) * ((r * B * q : ℕ) : ℝ) ^ 2) ^ t.val *
                  (2 * (B : ℝ) / ((r * B * q : ℕ) : ℝ)) ^ (2 * t.val) := by gcongr
            _ = (4 * ((r + J : ℕ) : ℝ) * (B : ℝ) ^ 2) ^ t.val := by
                rw [pow_mul, ← mul_pow]; congr 1; field_simp; ring
            _ ≤ (4 * ((r + J : ℕ) : ℝ) * (B : ℝ) ^ 2 + 1) ^ t.val :=
                pow_le_pow_left₀ (by positivity) (by linarith) _
            _ ≤ (4 * ((r + J : ℕ) : ℝ) * (B : ℝ) ^ 2 + 1) ^ d :=
                pow_le_pow_right₀ (by linarith [show (0 : ℝ) ≤ 4 * ((r + J : ℕ) : ℝ) * (B : ℝ) ^ 2 by positivity]) t.isLt.le
        · rw [ite_eq_right_iff.mpr fun h => absurd h hc, mul_zero]; positivity
    _ = (d : ℝ) * (4 * ((r + J : ℕ) : ℝ) * (B : ℝ) ^ 2 + 1) ^ d := by simp
    _ ≤ (2 : ℝ) ^ d * (4 * ((r + J : ℕ) : ℝ) * (B : ℝ) ^ 2 + 1) ^ d := by
        gcongr; exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    _ = K₀ ^ d := by rw [← mul_pow]; congr 1; simp only [K₀]; push_cast; ring

private lemma cfg_prop1_mean {r q B k : ℕ} (hr : 1 ≤ r) (hB : 1 ≤ B) (hq : 1 ≤ q)
    (a : Fin r → Fin (r * q) → Alpha k) (f : Selector k) :
    meanUniv (fun πP : Fin r → Equiv.Perm (Fin (r * B * q)) =>
      ∑ v : Fin (r * B * q), selectorPhi f (fun i => a i (cfgPOwner (πP i v)))) =
      ((r * B * q : ℕ) : ℝ) *
        ((∑ t : Fin r → Fin (r * q), selectorPhi f (fun i => a i (t i))) / (((r * q : ℕ) : ℝ) ^ r)) := by
  have hsingle : ∀ (v : Fin (r * B * q)) (x : Fin (r * q)),
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) => cfgPOwner (σ v) = x).card : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (r * B * q))) : ℝ) = 1 / ((r * q : ℕ) : ℝ) := by
    intro v x
    let slots := Finset.univ.filter fun s : Fin (r * B * q) => cfgPOwner s = x
    have hscard : slots.card = B := by
      let eP : Fin (r * B * q) ≃ Fin (B * (r * q)) := finCongr (by ring)
      have h := Finset.card_bij (s := slots)
        (t := Finset.univ.filter fun s : Fin (B * (r * q)) => s.val / B = x.val)
        (fun s _ => eP s)
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [slots, eP, cfgPOwner, Fin.ext_iff] using (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ _ _ h => eP.injective h)
        (fun s hs => ⟨eP.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.ext (by simpa [eP, cfgPOwner] using (Finset.mem_filter.mp hs).2)⟩, eP.apply_symm_apply s⟩)
      rw [h, card_div_eq_fin hB x]
    have hpart : (Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) => cfgPOwner (σ v) = x).card =
        ∑ s ∈ slots, (Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) => σ v = s).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, slots]
        exact ⟨fun h => ⟨σ v, h, rfl⟩, fun ⟨s, hs, h⟩ => h ▸ hs⟩
      · intro s₁ _ s₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro σ h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Nat.cast_sum, Finset.sum_div]
    simp_rw [meanUniv_perm_eq_single, Finset.sum_const, hscard, nsmul_eq_mul]
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrq : ((r * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by nlinarith)
    push_cast; field_simp
  have hterm : ∀ v : Fin (r * B * q),
      meanUniv (fun πP : Fin r → Equiv.Perm (Fin (r * B * q)) =>
        selectorPhi f (fun i => a i (cfgPOwner (πP i v)))) =
      (∑ t : Fin r → Fin (r * q), selectorPhi f (fun i => a i (t i))) / (((r * q : ℕ) : ℝ) ^ r) := by
    intro v
    simp only [meanUniv]
    have hsplit : ∑ πP : Fin r → Equiv.Perm (Fin (r * B * q)),
          selectorPhi f (fun i => a i (cfgPOwner (πP i v))) =
        ∑ t : Fin r → Fin (r * q),
          ((Finset.univ.filter fun πP : Fin r → Equiv.Perm (Fin (r * B * q)) =>
            ∀ i : Fin r, cfgPOwner (πP i v) = t i).card : ℝ) *
            selectorPhi f (fun i => a i (t i)) := by
      trans ∑ πP : Fin r → Equiv.Perm (Fin (r * B * q)), ∑ t : Fin r → Fin (r * q),
          if (fun i => cfgPOwner (πP i v)) = t then selectorPhi f (fun i => a i (t i)) else 0
      · refine Finset.sum_congr rfl fun πP _ => by simp
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1; exact_mod_cast congrArg Finset.card (show Finset.univ.filter
            (fun πP : Fin r → Equiv.Perm (Fin (r * B * q)) => (fun i => cfgPOwner (πP i v)) = t) =
            Finset.univ.filter (fun πP : Fin r → Equiv.Perm (Fin (r * B * q)) => ∀ i : Fin r, cfgPOwner (πP i v) = t i) by
          ext πP; rw [Finset.mem_filter, Finset.mem_filter]; simp [funext_iff])
    rw [hsplit, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_div_right_comm]
    have hfib : ((Finset.univ.filter fun πP : Fin r → Equiv.Perm (Fin (r * B * q)) =>
          ∀ i : Fin r, cfgPOwner (πP i v) = t i).card : ℝ) /
        (Fintype.card (Fin r → Equiv.Perm (Fin (r * B * q))) : ℝ) =
        1 / ((r * q : ℕ) : ℝ) ^ r := by
      rw [show (Finset.univ.filter fun πP : Fin r → Equiv.Perm (Fin (r * B * q)) =>
            ∀ i : Fin r, cfgPOwner (πP i v) = t i) =
          Fintype.piFinset (fun i : Fin r =>
            Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) => cfgPOwner (σ v) = t i) by
        ext πP; rw [Finset.mem_filter, Fintype.mem_piFinset]; simp only [Finset.mem_univ, true_and,
          Finset.mem_filter],
        Fintype.card_piFinset, Nat.cast_prod,
        show (Fintype.card (Fin r → Equiv.Perm (Fin (r * B * q))) : ℝ) =
          ∏ _i : Fin r, (Fintype.card (Equiv.Perm (Fin (r * B * q))) : ℝ) by simp,
        ← Finset.prod_div_distrib]
      simp_rw [hsingle, Finset.prod_const, Finset.card_fin, one_div, inv_pow]
    rw [hfib, one_div, inv_mul_eq_div]
  simp only [meanUniv] at hterm ⊢
  rw [Finset.sum_comm, Finset.sum_div]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma cfg_prop2_mean_ge {r J q B : ℕ} (hr : 2 ≤ r) (hB : r ≤ B) (hq : 1 ≤ q)
    {ν : ℝ} (hν : 0 < ν) {A A' : Finset (Fin (r * B * q))} (hdisj : Disjoint A A')
    (hA : ν * ((r * B * q : ℕ) : ℝ) ≤ (A.card : ℝ))
    (hA' : ν * ((r * B * q : ℕ) : ℝ) ≤ (A'.card : ℝ)) :
    (J : ℝ) * ((r * B * q : ℕ) : ℝ) * ν ^ 2 / (r : ℝ) ≤
      meanUniv (fun πW : Fin J → Equiv.Perm (Fin (r * B * q)) =>
        ((Finset.univ.filter fun w : Fin J × Fin (B * q) =>
          (∃ v ∈ A, cfgWOwner (πW w.1 v) = w.2) ∧
          (∃ v' ∈ A', cfgWOwner (πW w.1 v') = w.2)).card : ℝ)) := by
  have hM2 : 2 ≤ r * B * q :=
    calc 2 ≤ r := hr
      _ = r * 1 * 1 := by ring
      _ ≤ r * B * q := Nat.mul_le_mul (Nat.mul_le_mul_left r (by omega)) hq
  have hMpos : (0 : ℝ) < ((r * B * q : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hone : ∀ w : Fin J × Fin (B * q), ν ^ 2 ≤
      ((Finset.univ.filter fun πW : Fin J → Equiv.Perm (Fin (r * B * q)) =>
        (∃ v ∈ A, cfgWOwner (πW w.1 v) = w.2) ∧
        (∃ v' ∈ A', cfgWOwner (πW w.1 v') = w.2)).card : ℝ) /
      (Fintype.card (Fin J → Equiv.Perm (Fin (r * B * q))) : ℝ) := by
    intro ⟨j, y⟩
    let s₀ : Fin (r * B * q) := ⟨r * y.val, by nlinarith [y.isLt]⟩
    let s₁ : Fin (r * B * q) := ⟨r * y.val + 1, by nlinarith [y.isLt]⟩
    have hs01 : s₀ ≠ s₁ := fun h => by have := congrArg Fin.val h; simp [s₀, s₁] at this
    have ho0 : cfgWOwner s₀ = y := Fin.ext (by
      simp only [cfgWOwner, s₀, Nat.mul_div_right _ (show 0 < r by omega)])
    have ho1 : cfgWOwner s₁ = y := Fin.ext (by
      simp only [cfgWOwner, s₁, Nat.mul_add_div (show 0 < r by omega),
        Nat.div_eq_of_lt (show 1 < r by omega), add_zero])
    let GoodJ := Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) =>
      (∃ v ∈ A, cfgWOwner (σ v) = y) ∧ (∃ v' ∈ A', cfgWOwner (σ v') = y)
    have hsub : (A ×ˢ A').biUnion (fun p => Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) =>
        σ p.1 = s₀ ∧ σ p.2 = s₁) ⊆ GoodJ := by
      intro σ hσ
      rcases Finset.mem_biUnion.mp hσ with ⟨⟨v, v'⟩, hp, hmem⟩
      rcases Finset.mem_product.mp hp with ⟨hv, hv'⟩
      rcases (Finset.mem_filter.mp hmem).2 with ⟨h0, h1⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, h0 ▸ ho0⟩, ⟨v', hv', h1 ▸ ho1⟩⟩
    have hGoodJ : ν ^ 2 ≤ (GoodJ.card : ℝ) / (Fintype.card (Equiv.Perm (Fin (r * B * q))) : ℝ) := by
      have hdisj_b : ∀ p₁ ∈ A ×ˢ A', ∀ p₂ ∈ A ×ˢ A', p₁ ≠ p₂ →
          Disjoint (Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) => σ p₁.1 = s₀ ∧ σ p₁.2 = s₁)
            (Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) => σ p₂.1 = s₀ ∧ σ p₂.2 = s₁) := by
        intro p₁ _ p₂ _ hne
        rw [Finset.disjoint_left]; intro σ h1 h2
        rcases (Finset.mem_filter.mp h1).2 with ⟨a1, b1⟩
        rcases (Finset.mem_filter.mp h2).2 with ⟨a2, b2⟩
        exact hne (Prod.ext (σ.injective (a1.trans a2.symm)) (σ.injective (b1.trans b2.symm)))
      have hcard_ge : ∑ p ∈ A ×ˢ A',
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) => σ p.1 = s₀ ∧ σ p.2 = s₁).card ≤
          GoodJ.card := by
        rw [← Finset.card_biUnion hdisj_b]; exact Finset.card_le_card hsub
      have hterm : ∀ p ∈ A ×ˢ A',
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) => σ p.1 = s₀ ∧ σ p.2 = s₁).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin (r * B * q))) : ℝ) =
          1 / (((r * B * q : ℕ) : ℝ) * (((r * B * q : ℕ) : ℝ) - 1)) := by
        intro ⟨v, v'⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hv, hv'⟩
        exact meanUniv_perm_eq_pair (fun h => Finset.disjoint_left.mp hdisj hv (h ▸ hv')) hs01
      calc ν ^ 2 ≤ ((A.card : ℝ) * (A'.card : ℝ)) / (((r * B * q : ℕ) : ℝ) * ((r * B * q : ℕ) : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [mul_le_mul hA hA' (by positivity) (Nat.cast_nonneg _)]
        _ ≤ ((A.card : ℝ) * (A'.card : ℝ)) / (((r * B * q : ℕ) : ℝ) * (((r * B * q : ℕ) : ℝ) - 1)) := by
            refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
            · have : (2 : ℝ) ≤ ((r * B * q : ℕ) : ℝ) := by exact_mod_cast hM2
              nlinarith
            · nlinarith
        _ = ∑ _p ∈ A ×ˢ A', 1 / (((r * B * q : ℕ) : ℝ) * (((r * B * q : ℕ) : ℝ) - 1)) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul A.card A'.card, mul_one_div]
        _ = (∑ p ∈ A ×ˢ A', ((Finset.univ.filter fun σ : Equiv.Perm (Fin (r * B * q)) =>
              σ p.1 = s₀ ∧ σ p.2 = s₁).card : ℝ)) /
            (Fintype.card (Equiv.Perm (Fin (r * B * q))) : ℝ) := by
            rw [Finset.sum_div, Finset.sum_congr rfl hterm]
        _ ≤ (GoodJ.card : ℝ) / (Fintype.card (Equiv.Perm (Fin (r * B * q))) : ℝ) := by
            gcongr; exact_mod_cast hcard_ge
    refine hGoodJ.trans_eq ?_
    have hpi : (Finset.univ.filter fun πW : Fin J → Equiv.Perm (Fin (r * B * q)) =>
          (∃ v ∈ A, cfgWOwner (πW j v) = y) ∧ (∃ v' ∈ A', cfgWOwner (πW j v') = y)) =
        Fintype.piFinset fun j' : Fin J => if j' = j then GoodJ else Finset.univ := by
      ext πW; rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp only [Finset.mem_univ, true_and, GoodJ]
      constructor
      · intro h j'; split_ifs with hjj'
        · subst hjj'; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · exact Finset.mem_univ _
      · intro h; have hj := h j; simp only [↓reduceIte] at hj; exact (Finset.mem_filter.mp hj).2
    rw [hpi, Fintype.card_piFinset, Nat.cast_prod,
      show (Fintype.card (Fin J → Equiv.Perm (Fin (r * B * q))) : ℝ) =
        ∏ _j' : Fin J, (Fintype.card (Equiv.Perm (Fin (r * B * q))) : ℝ) by simp,
      ← Finset.prod_div_distrib]
    symm
    refine Finset.prod_eq_single j (fun j' _ hne => ?_) (fun h => absurd (Finset.mem_univ j) h) |>.trans (by simp)
    simp only [ite_eq_right_iff.mpr fun h => absurd h hne, Finset.card_univ]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simp only [meanUniv, Finset.card_filter, Nat.cast_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  calc (J : ℝ) * ((r * B * q : ℕ) : ℝ) * ν ^ 2 / (r : ℝ)
      = ∑ _w : Fin J × Fin (B * q), ν ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
    _ ≤ ∑ w : Fin J × Fin (B * q),
          ((Finset.univ.filter fun πW : Fin J → Equiv.Perm (Fin (r * B * q)) =>
            (∃ v ∈ A, cfgWOwner (πW w.1 v) = w.2) ∧
            (∃ v' ∈ A', cfgWOwner (πW w.1 v') = w.2)).card : ℝ) /
          (Fintype.card (Fin J → Equiv.Perm (Fin (r * B * q))) : ℝ) :=
        Finset.sum_le_sum fun w _ => hone w
    _ = _ := Finset.sum_congr rfl fun w _ => by
        congr 1; rw [Finset.card_filter, Nat.cast_sum]

private lemma prop2_of_pos_count {r J q B k : ℕ} {τ : ℝ} (π : CfgPerm r J q B)
    (hgirth : GirthAtLeast (cfgGraph π) 6)
    (hpos : ∀ A A' : Finset (Fin (r * B * q)), Disjoint A A' →
      (τ / (2 : ℝ) ^ k) * ((r * B * q : ℕ) : ℝ) ≤ (A.card : ℝ) →
      (τ / (2 : ℝ) ^ k) * ((r * B * q : ℕ) : ℝ) ≤ (A'.card : ℝ) →
      0 < cfgProp2Count π A A') :
    (cfgToStructure π hgirth).Prop2 k τ := by
  intro b hcompat
  let A0 : (Fin k → Bool) → Finset (Fin (r * B * q)) := fun y =>
    Finset.univ.filter fun v => b v = (y, false)
  let A1 : (Fin k → Bool) → Finset (Fin (r * B * q)) := fun y =>
    Finset.univ.filter fun v => b v = (y, true)
  let f : Selector k := fun y => decide ((A0 y).card < (A1 y).card)
  refine ⟨f, ?_⟩
  have hsmall : ∀ y : Fin k → Bool,
      ((if (A0 y).card < (A1 y).card then A0 y else A1 y).card : ℝ) ≤
        (τ / (2 : ℝ) ^ k) * ((r * B * q : ℕ) : ℝ) := by
    intro y
    by_contra hgt
    push Not at hgt
    have hdisj : Disjoint (A0 y) (A1 y) := by
      rw [Finset.disjoint_left]; intro v h0 h1
      have := (Finset.mem_filter.mp h0).2.symm.trans (Finset.mem_filter.mp h1).2
      simp at this
    have h0ge : (τ / (2 : ℝ) ^ k) * ((r * B * q : ℕ) : ℝ) ≤ ((A0 y).card : ℝ) := by
      split_ifs at hgt with hlt
      · exact hgt.le
      · have : (A1 y).card ≤ (A0 y).card := by omega
        linarith [Nat.cast_le (α := ℝ).mpr this]
    have h1ge : (τ / (2 : ℝ) ^ k) * ((r * B * q : ℕ) : ℝ) ≤ ((A1 y).card : ℝ) := by
      split_ifs at hgt with hlt
      · have : (A0 y).card ≤ (A1 y).card := by omega
        linarith [Nat.cast_le (α := ℝ).mpr this]
      · exact hgt.le
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hpos (A0 y) (A1 y) hdisj h0ge h1ge)
    rcases (Finset.mem_filter.mp hw).2 with ⟨⟨v0, hv0, hw0⟩, ⟨v1, hv1, hw1⟩⟩
    obtain ⟨z, hz0, hz1⟩ := hcompat (finProdFinEquiv w) v0
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [cfgToStructure] using hw0⟩) v1
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [cfgToStructure] using hw1⟩)
    rw [(Finset.mem_filter.mp hv0).2] at hz0
    rw [(Finset.mem_filter.mp hv1).2] at hz1
    exact alphaAdj_no_common_pair y z ⟨hz0, hz1⟩
  have hsub : (Finset.univ.filter fun v : Fin (r * B * q) => (b v).2 ≠ f (b v).1) ⊆
      Finset.univ.biUnion fun y : Fin k → Bool => if (A0 y).card < (A1 y).card then A0 y else A1 y := by
    intro v hv
    have hne := (Finset.mem_filter.mp hv).2
    refine Finset.mem_biUnion.mpr ⟨(b v).1, Finset.mem_univ _, ?_⟩
    simp only [f] at hne
    by_cases hlt : (A0 (b v).1).card < (A1 (b v).1).card
    · simp only [hlt, decide_true, ↓reduceIte] at hne ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext rfl (Bool.eq_false_iff.mpr hne)⟩
    · simp only [hlt, decide_false, ↓reduceIte] at hne ⊢
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext rfl (Bool.eq_true_of_not_eq_false hne)⟩
  calc ((Finset.univ.filter fun v : Fin (r * B * q) => (b v).2 ≠ f (b v).1).card : ℝ)
      ≤ ∑ y : Fin k → Bool, ((if (A0 y).card < (A1 y).card then A0 y else A1 y).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _y : Fin k → Bool, (τ / (2 : ℝ) ^ k) * ((r * B * q : ℕ) : ℝ) :=
        Finset.sum_le_sum fun y _ => hsmall y
    _ = τ * ((r * B * q : ℕ) : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp

private lemma cfg_exists_initial {r J q B k d : ℕ} (hr : 2 ≤ r) (hB : r ≤ B) (hJ : 1 ≤ J)
    (hq : 1 ≤ q) (hM : 4 * d ≤ r * B * q) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ)
    (hprob1 : (2 : ℝ) ^ ((k + 1) * (r * (r * q)) + 2 ^ k) *
      Real.exp (-((r * B * q : ℕ) : ℝ) * (δ / 32) ^ 2 / (2 * (r : ℝ) * (2 * (k + 1 : ℝ)) ^ 2)) < 1 / 4)
    (hprob2 : (3 : ℝ) ^ (r * B * q) *
      Real.exp (-(J : ℝ) * ((r * B * q : ℕ) : ℝ) * (τ / (2 : ℝ) ^ k) ^ 4 / (32 * (r : ℝ) ^ 2)) < 1 / 4) :
    ∃ π : CfgPerm r J q B,
      (∀ (a : Fin r → Fin (r * q) → Alpha k) (f : Selector k),
        cfgProp1Sum π a f ≤ ((r * B * q : ℕ) : ℝ) *
          ((∑ t : Fin r → Fin (r * q), selectorPhi f (fun i => a i (t i))) / (((r * q : ℕ) : ℝ) ^ r)) +
          ((r * B * q : ℕ) : ℝ) * (δ / 32)) ∧
      (∀ A A' : Finset (Fin (r * B * q)), Disjoint A A' →
        (τ / (2 : ℝ) ^ k) * ((r * B * q : ℕ) : ℝ) ≤ (A.card : ℝ) →
        (τ / (2 : ℝ) ^ k) * ((r * B * q : ℕ) : ℝ) ≤ (A'.card : ℝ) →
        (J : ℝ) * ((r * B * q : ℕ) : ℝ) * (τ / (2 : ℝ) ^ k) ^ 2 / (2 * (r : ℝ)) ≤
          ((cfgProp2Count π A A' : ℕ) : ℝ)) ∧
      scCount (d := d) π ≤ 4 * (8 * (r + J) * B ^ 2 + 2) ^ d := by
  set M := r * B * q
  set l := r * q
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hq)
  set C₀ := 8 * (r + J) * B ^ 2 + 2
  set ν := τ / (2 : ℝ) ^ k
  have hν_pos : 0 < ν := by positivity
  let Bad1P : (Fin r → Equiv.Perm (Fin M)) → Prop := fun πP =>
    ∃ (a : Fin r → Fin l → Alpha k) (f : Selector k),
      (M : ℝ) * ((∑ t : Fin r → Fin l, selectorPhi f (fun i => a i (t i))) / ((l : ℝ) ^ r)) +
        (M : ℝ) * (δ / 32) ≤
      ∑ v : Fin M, selectorPhi f (fun i => a i (cfgPOwner (πP i v)))
  let Bad2W : (Fin J → Equiv.Perm (Fin M)) → Prop := fun πW =>
    ∃ (A A' : Finset (Fin M)), Disjoint A A' ∧
      ν * (M : ℝ) ≤ (A.card : ℝ) ∧ ν * (M : ℝ) ≤ (A'.card : ℝ) ∧
      ((Finset.univ.filter fun w : Fin J × Fin (B * q) =>
        (∃ v ∈ A, cfgWOwner (πW w.1 v) = w.2) ∧
        (∃ v' ∈ A', cfgWOwner (πW w.1 v') = w.2)).card : ℝ) ≤
      (J : ℝ) * (M : ℝ) * ν ^ 2 / (2 * (r : ℝ))
  let BadSC : CfgPerm r J q B → Prop := fun π => 4 * C₀ ^ d + 1 ≤ scCount (d := d) π
  have h1_frac : ((Finset.univ.filter Bad1P).card : ℝ) /
      (Fintype.card (Fin r → Equiv.Perm (Fin M)) : ℝ) < 1 / 4 := by
    have hcov : Finset.univ.filter Bad1P ⊆
        (Finset.univ : Finset ((Fin r → Fin l → Alpha k) × Selector k)).biUnion fun af =>
          Finset.univ.filter fun πP : Fin r → Equiv.Perm (Fin M) =>
            (M : ℝ) * ((∑ t : Fin r → Fin l, selectorPhi af.2 (fun i => af.1 i (t i))) / ((l : ℝ) ^ r)) +
              (M : ℝ) * (δ / 32) ≤
            ∑ v : Fin M, selectorPhi af.2 (fun i => af.1 i (cfgPOwner (πP i v))) := by
      intro πP h
      rcases (Finset.mem_filter.mp h).2 with ⟨a, f, haf⟩
      exact Finset.mem_biUnion.mpr ⟨(a, f), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haf⟩⟩
    have hcard_af : (Fintype.card ((Fin r → Fin l → Alpha k) × Selector k) : ℝ) =
        (2 : ℝ) ^ ((k + 1) * (r * l) + 2 ^ k) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        card_alpha, show Fintype.card (Selector k) = 2 ^ 2 ^ k by
          simp [Selector, Fintype.card_bool, Fintype.card_fin]]
      push_cast; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    have heach : ∀ af : (Fin r → Fin l → Alpha k) × Selector k,
        ((Finset.univ.filter fun πP : Fin r → Equiv.Perm (Fin M) =>
          (M : ℝ) * ((∑ t : Fin r → Fin l, selectorPhi af.2 (fun i => af.1 i (t i))) / ((l : ℝ) ^ r)) +
            (M : ℝ) * (δ / 32) ≤
          ∑ v : Fin M, selectorPhi af.2 (fun i => af.1 i (cfgPOwner (πP i v)))).card : ℝ) /
        (Fintype.card (Fin r → Equiv.Perm (Fin M)) : ℝ) ≤
        Real.exp (-(M : ℝ) * (δ / 32) ^ 2 / (2 * (r : ℝ) * (2 * (k + 1 : ℝ)) ^ 2)) := by
      intro ⟨a, f⟩
      let F : (Fin r → Equiv.Perm (Fin M)) → ℝ := fun πP =>
        ∑ v : Fin M, selectorPhi f (fun i => a i (cfgPOwner (πP i v)))
      have haz := azuma_perms r M F (2 * (k + 1 : ℝ)) ((M : ℝ) * (δ / 32)) (by positivity) (by positivity)
        (fun πP t x y => by
          let ρ : CfgPerm r J q B := Sum.elim πP (fun _ => 1)
          have h := cfgProp1Sum_switch_le ρ (Sum.inl t) x y a f
          simpa [F, cfgProp1Sum, ρ, cfgSwitch, Function.update] using h)
      have hmn := cfg_prop1_mean (r := r) (q := q) (B := B) (by omega) (by omega) hq a f
      dsimp only [F, meanUniv] at haz hmn ⊢
      rw [hmn] at haz
      refine haz.trans_eq ?_
      congr 1; field_simp
    calc ((Finset.univ.filter Bad1P).card : ℝ) / (Fintype.card (Fin r → Equiv.Perm (Fin M)) : ℝ)
        ≤ (∑ af : (Fin r → Fin l → Alpha k) × Selector k,
            ((Finset.univ.filter fun πP : Fin r → Equiv.Perm (Fin M) =>
              (M : ℝ) * ((∑ t : Fin r → Fin l, selectorPhi af.2 (fun i => af.1 i (t i))) / ((l : ℝ) ^ r)) +
                (M : ℝ) * (δ / 32) ≤
              ∑ v : Fin M, selectorPhi af.2 (fun i => af.1 i (cfgPOwner (πP i v)))).card : ℝ)) /
          (Fintype.card (Fin r → Equiv.Perm (Fin M)) : ℝ) := by
          gcongr; exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ af, _ / _ := Finset.sum_div _ _ _
      _ ≤ ∑ _af : (Fin r → Fin l → Alpha k) × Selector k,
            Real.exp (-(M : ℝ) * (δ / 32) ^ 2 / (2 * (r : ℝ) * (2 * (k + 1 : ℝ)) ^ 2)) :=
          Finset.sum_le_sum fun af _ => heach af
      _ = (2 : ℝ) ^ ((k + 1) * (r * l) + 2 ^ k) *
            Real.exp (-(M : ℝ) * (δ / 32) ^ 2 / (2 * (r : ℝ) * (2 * (k + 1 : ℝ)) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_af]
      _ < 1 / 4 := hprob1
  have h2_frac : ((Finset.univ.filter Bad2W).card : ℝ) /
      (Fintype.card (Fin J → Equiv.Perm (Fin M)) : ℝ) < 1 / 4 := by
    let Pairs := Finset.univ.filter fun P : Finset (Fin M) × Finset (Fin M) =>
      Disjoint P.1 P.2 ∧ ν * (M : ℝ) ≤ (P.1.card : ℝ) ∧ ν * (M : ℝ) ≤ (P.2.card : ℝ)
    have hPcard : (Pairs.card : ℝ) ≤ (3 : ℝ) ^ M := by
      have hle : Pairs.card ≤ Fintype.card (Fin M → Fin 3) := by
        rw [← Finset.card_univ]
        refine Finset.card_le_card_of_injOn (fun P v => if v ∈ P.1 then 0 else if v ∈ P.2 then 1 else 2)
          (fun _ _ => Finset.mem_univ _) fun P₁ hP₁ P₂ hP₂ heq => ?_
        have hd₁ := (Finset.mem_filter.mp hP₁).2.1
        have hd₂ := (Finset.mem_filter.mp hP₂).2.1
        refine Prod.ext (Finset.ext fun v => ?_) (Finset.ext fun v => ?_)
        · have hv := congrFun heq v; dsimp at hv
          by_cases h1 : v ∈ P₁.1 <;> by_cases h2 : v ∈ P₂.1 <;> simp [h1, h2] at hv ⊢
          · split_ifs at hv <;> simp at hv
          · split_ifs at hv <;> simp at hv
        · have hv := congrFun heq v; dsimp at hv
          by_cases h1 : v ∈ P₁.2 <;> by_cases h2 : v ∈ P₂.2
          · simp [h1, h2]
          · have ha1 : v ∉ P₁.1 := fun h => Finset.disjoint_left.mp hd₁ h h1
            simp [ha1, h1, h2] at hv; split_ifs at hv <;> simp at hv
          · have ha2 : v ∉ P₂.1 := fun h => Finset.disjoint_left.mp hd₂ h h2
            simp [ha2, h1, h2] at hv; split_ifs at hv <;> simp at hv
          · simp [h1, h2]
      exact (Nat.cast_le.mpr hle).trans_eq (by simp)
    have hcov : Finset.univ.filter Bad2W ⊆ Pairs.biUnion fun P =>
        Finset.univ.filter fun πW : Fin J → Equiv.Perm (Fin M) =>
          ((Finset.univ.filter fun w : Fin J × Fin (B * q) =>
            (∃ v ∈ P.1, cfgWOwner (πW w.1 v) = w.2) ∧
            (∃ v' ∈ P.2, cfgWOwner (πW w.1 v') = w.2)).card : ℝ) ≤
          (J : ℝ) * (M : ℝ) * ν ^ 2 / (2 * (r : ℝ)) := by
      intro πW h
      rcases (Finset.mem_filter.mp h).2 with ⟨A, A', hd, hA, hA', hle⟩
      exact Finset.mem_biUnion.mpr ⟨(A, A'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, hA, hA'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩⟩
    have heach : ∀ P ∈ Pairs,
        ((Finset.univ.filter fun πW : Fin J → Equiv.Perm (Fin M) =>
          ((Finset.univ.filter fun w : Fin J × Fin (B * q) =>
            (∃ v ∈ P.1, cfgWOwner (πW w.1 v) = w.2) ∧
            (∃ v' ∈ P.2, cfgWOwner (πW w.1 v') = w.2)).card : ℝ) ≤
          (J : ℝ) * (M : ℝ) * ν ^ 2 / (2 * (r : ℝ))).card : ℝ) /
        (Fintype.card (Fin J → Equiv.Perm (Fin M)) : ℝ) ≤
        Real.exp (-(J : ℝ) * (M : ℝ) * ν ^ 4 / (32 * (r : ℝ) ^ 2)) := by
      rintro ⟨A, A'⟩ hP
      rcases (Finset.mem_filter.mp hP).2 with ⟨hd, hA, hA'⟩
      let G : (Fin J → Equiv.Perm (Fin M)) → ℝ := fun πW =>
        ((Finset.univ.filter fun w : Fin J × Fin (B * q) =>
          (∃ v ∈ A, cfgWOwner (πW w.1 v) = w.2) ∧
          (∃ v' ∈ A', cfgWOwner (πW w.1 v') = w.2)).card : ℝ)
      set u := (J : ℝ) * (M : ℝ) * ν ^ 2 / (2 * (r : ℝ))
      have hmn := cfg_prop2_mean_ge (J := J) hr hB hq hν_pos hd hA hA'
      have hu_pos : 0 < u := by positivity
      have haz := azuma_perms J M (fun πW => -G πW) 2 u (by norm_num) hu_pos
        (fun πW t x y => by
          let ρ : CfgPerm r J q B := Sum.elim (fun _ => 1) πW
          have h := cfgProp2Count_switch_le ρ (Sum.inr t) x y A A'
          rw [show -G (Function.update πW t (πW t * Equiv.swap x y)) - -G πW =
            -(G (Function.update πW t (πW t * Equiv.swap x y)) - G πW) by ring, abs_neg]
          have heq1 : G (Function.update πW t (πW t * Equiv.swap x y)) =
              ((cfgProp2Count (cfgSwitch ρ (Sum.inr t) x y) A A' : ℕ) : ℝ) :=
            congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by
              ext w; simp [ρ, cfgSwitch, Function.update]; exact Iff.rfl))
          have heq2 : G πW = ((cfgProp2Count ρ A A' : ℕ) : ℝ) :=
            congrArg (Nat.cast (R := ℝ)) (congrArg Finset.card (by
              ext w; rw [Finset.mem_filter, Finset.mem_filter]; simp [ρ]; exact Iff.rfl))
          rw [heq1, heq2]; exact h)
      have hsub : (Finset.univ.filter fun πW => G πW ≤ u) ⊆
          Finset.univ.filter fun πW =>
            ((∑ ρ, -G ρ) / (Fintype.card (Fin J → Equiv.Perm (Fin M)) : ℝ)) + u ≤ -G πW := by
        intro πW hπW
        have hle := (Finset.mem_filter.mp hπW).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hmn' : (2 : ℝ) * u ≤ (∑ ρ, G ρ) / (Fintype.card (Fin J → Equiv.Perm (Fin M)) : ℝ) := by
          have : (2 : ℝ) * u = (J : ℝ) * (M : ℝ) * ν ^ 2 / (r : ℝ) := by simp only [u]; ring
          rwa [← this] at hmn
        rw [Finset.sum_neg_distrib, neg_div]
        linarith
      calc _ ≤ ((Finset.univ.filter fun πW =>
              ((∑ ρ, -G ρ) / (Fintype.card (Fin J → Equiv.Perm (Fin M)) : ℝ)) + u ≤ -G πW).card : ℝ) /
            (Fintype.card (Fin J → Equiv.Perm (Fin M)) : ℝ) := by
            gcongr
        _ ≤ Real.exp (-u ^ 2 / (2 * (J : ℝ) * (M : ℝ) * 2 ^ 2)) := haz
        _ = Real.exp (-(J : ℝ) * (M : ℝ) * ν ^ 4 / (32 * (r : ℝ) ^ 2)) := by
            congr 1; simp only [u]; have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp; ring
    calc ((Finset.univ.filter Bad2W).card : ℝ) / (Fintype.card (Fin J → Equiv.Perm (Fin M)) : ℝ)
        ≤ (∑ P ∈ Pairs, _) / _ := by gcongr; exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ P ∈ Pairs, _ / _ := Finset.sum_div _ _ _
      _ ≤ ∑ _P ∈ Pairs, Real.exp (-(J : ℝ) * (M : ℝ) * ν ^ 4 / (32 * (r : ℝ) ^ 2)) := Finset.sum_le_sum heach
      _ = (Pairs.card : ℝ) * Real.exp (-(J : ℝ) * (M : ℝ) * ν ^ 4 / (32 * (r : ℝ) ^ 2)) := by simp
      _ ≤ (3 : ℝ) ^ M * Real.exp (-(J : ℝ) * (M : ℝ) * ν ^ 4 / (32 * (r : ℝ) ^ 2)) := by gcongr
      _ < 1 / 4 := hprob2
  have hsc_frac : ((Finset.univ.filter BadSC).card : ℝ) /
      (Fintype.card (CfgPerm r J q B) : ℝ) ≤ 1 / 4 := by
    have hmn := cfg_sc_mean_le (r := r) (J := J) (q := q) (B := B) (d := d) (by omega) hB hM
    have hC0_pos : (0 : ℝ) < (C₀ : ℝ) ^ d := by
      have : 1 ≤ C₀ := by simp only [C₀]; omega
      positivity
    have hmark : ((4 * C₀ ^ d + 1 : ℕ) : ℝ) * ((Finset.univ.filter BadSC).card : ℝ) ≤
        ∑ π : CfgPerm r J q B, (scCount (d := d) π : ℝ) := by
      calc _ = ∑ _π ∈ Finset.univ.filter BadSC, ((4 * C₀ ^ d + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ π ∈ Finset.univ.filter BadSC, (scCount (d := d) π : ℝ) :=
            Finset.sum_le_sum fun π hπ => Nat.cast_le.mpr (Finset.mem_filter.mp hπ).2
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have hcard_pos : (0 : ℝ) < (Fintype.card (CfgPerm r J q B) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [meanUniv, div_le_iff₀ hcard_pos] at hmn
    rw [div_le_iff₀ hcard_pos]
    push_cast at hmark
    nlinarith
  let e : CfgPerm r J q B ≃ (Fin r → Equiv.Perm (Fin M)) × (Fin J → Equiv.Perm (Fin M)) :=
    Equiv.sumArrowEquivProdArrow _ _ _
  have hlift1 : ((Finset.univ.filter fun π : CfgPerm r J q B => Bad1P (fun i => π (Sum.inl i))).card : ℝ) /
      (Fintype.card (CfgPerm r J q B) : ℝ) < 1 / 4 := by
    refine (?_ : _ = _).trans_lt h1_frac
    have hc : (Finset.univ.filter fun π : CfgPerm r J q B => Bad1P (fun i => π (Sum.inl i))).card =
        (Finset.univ.filter Bad1P).card * Fintype.card (Fin J → Equiv.Perm (Fin M)) := by
      rw [← Finset.card_univ (α := Fin J → Equiv.Perm (Fin M)), ← Finset.card_product]
      exact Finset.card_bij (fun π _ => e π)
        (fun π hπ => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hπ).2⟩, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun ⟨a, b⟩ h => ⟨e.symm (a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2⟩, e.apply_symm_apply _⟩)
    rw [hc, Fintype.card_congr e, Fintype.card_prod]
    rw [Nat.cast_mul (Finset.univ.filter Bad1P).card,
      Nat.cast_mul (Fintype.card (Fin r → Equiv.Perm (Fin M)))]
    exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hlift2 : ((Finset.univ.filter fun π : CfgPerm r J q B => Bad2W (fun j => π (Sum.inr j))).card : ℝ) /
      (Fintype.card (CfgPerm r J q B) : ℝ) < 1 / 4 := by
    refine (?_ : _ = _).trans_lt h2_frac
    have hc : (Finset.univ.filter fun π : CfgPerm r J q B => Bad2W (fun j => π (Sum.inr j))).card =
        Fintype.card (Fin r → Equiv.Perm (Fin M)) * (Finset.univ.filter Bad2W).card := by
      rw [← Finset.card_univ (α := Fin r → Equiv.Perm (Fin M)), ← Finset.card_product]
      exact Finset.card_bij (fun π _ => e π)
        (fun π hπ => Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun ⟨a, b⟩ h => ⟨e.symm (a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2⟩, e.apply_symm_apply _⟩)
    rw [hc, Fintype.card_congr e, Fintype.card_prod]
    rw [Nat.cast_mul (Fintype.card (Fin r → Equiv.Perm (Fin M))),
      Nat.cast_mul (Fintype.card (Fin r → Equiv.Perm (Fin M)))]
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let B1 := Finset.univ.filter fun π : CfgPerm r J q B => Bad1P (fun i => π (Sum.inl i))
  let B2 := Finset.univ.filter fun π : CfgPerm r J q B => Bad2W (fun j => π (Sum.inr j))
  let B3 := Finset.univ.filter BadSC
  have hcard_lt : (B1 ∪ B2 ∪ B3).card < (Finset.univ : Finset (CfgPerm r J q B)).card := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (CfgPerm r J q B) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hu : ((B1 ∪ B2 ∪ B3).card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hsum : ((B1 ∪ B2 ∪ B3).card : ℝ) / (Fintype.card (CfgPerm r J q B) : ℝ) < 1 := by
      let N : ℝ := (Fintype.card (CfgPerm r J q B) : ℝ)
      have hdiv : ((B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ)) / N =
          (B1.card : ℝ) / N + (B2.card : ℝ) / N + (B3.card : ℝ) / N := by ring
      have hb1 : (B1.card : ℝ) / N < 1 / 4 := hlift1
      have hb2 : (B2.card : ℝ) / N < 1 / 4 := hlift2
      have hb3 : (B3.card : ℝ) / N ≤ 1 / 4 := hsc_frac
      have hle : ((B1 ∪ B2 ∪ B3).card : ℝ) / N ≤ ((B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ)) / N :=
        div_le_div_of_nonneg_right hu hcard_pos.le
      linarith only [hle, hdiv, hb1, hb2, hb3]
    rw [div_lt_one hcard_pos, ← Finset.card_univ] at hsum
    exact Nat.cast_lt.mp hsum
  obtain ⟨π, _, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hn1 : ¬ Bad1P (fun i => π (Sum.inl i)) := fun h => hnot (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hn2 : ¬ Bad2W (fun j => π (Sum.inr j)) := fun h => hnot (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hn3 : ¬ BadSC π := fun h => hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  refine ⟨π, fun a f => ?_, fun A A' hd hA hA' => ?_, by simp only [BadSC] at hn3; omega⟩
  · by_contra hgt; push Not at hgt; exact hn1 ⟨a, f, hgt.le⟩
  · by_contra hlt; push Not at hlt
    have hlt' : ((Finset.univ.filter fun w : Fin J × Fin (B * q) =>
        (∃ v ∈ A, cfgWOwner (π (Sum.inr w.1) v) = w.2) ∧
        (∃ v' ∈ A', cfgWOwner (π (Sum.inr w.1) v') = w.2)).card : ℝ) ≤
        (J : ℝ) * (M : ℝ) * ν ^ 2 / (2 * (r : ℝ)) :=
      (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card fun w hw => by
        rw [Finset.mem_filter]; exact (Finset.mem_filter.mp hw))).trans hlt.le
    exact hn2 ⟨A, A', hd, hA, hA', hlt'⟩

/-- Section 3.4: existence of bounded-degree, arbitrarily high-girth, connected `H ∈ ℒ_r`
    satisfying `Prop1`, `Prop2`, `(L7)`, exact `r` parents, and exact minimum degree & degeneracy `r`,
    for any aspect exponent `λ_exp ≥ 1`. -/
theorem exists_good_lr_graph (r : ℕ) (hr : 2 ≤ r) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (lam : ℝ) (hlam : 1 ≤ lam) :
    ∃ (k l₀ C : ℕ) (τ : ℝ),
      1 ≤ k ∧ 1 ≤ l₀ ∧ 0 < τ ∧ τ < 1 / 2 ∧
      ((r : ℝ) + 1) - δ < (k + 1 : ℝ) ∧
      lam * (((r : ℝ) + 1) - δ) < (k + 1 : ℝ) ∧
      binEnt τ + (k + 1 : ℝ) * τ ≤ δ / 16 ∧
      (∀ (μ : Fin r → Alpha k → ℝ),
        (∀ j : Fin r, IsRegularDist (δ / (32 * ((r : ℝ) + 1) ^ 2)) (μ j)) →
        ∀ f : Selector k,
          ∑ T : Fin r → Alpha k, (∏ j : Fin r, μ j (T j)) * selectorPhi f T ≤
            (k + 1 : ℝ) - ((r : ℝ) + 1) + δ / 16 +
              (r : ℝ) * ((r : ℝ) + 1) * (δ / (32 * ((r : ℝ) + 1) ^ 2))) ∧
      (∀ l : ℕ, l₀ ≤ l → Filter.Tendsto
        (regularFailProb k (lam * (((r : ℝ) + 1) - δ)) (δ / (32 * ((r : ℝ) + 1) ^ 2)) l)
        Filter.atTop (nhds 0)) ∧
      ∀ g : ℕ, 3 ≤ g →
        ∃ H : StructureL_r r,
          l₀ ≤ H.l ∧ 1 ≤ H.M ∧
          lam * (((r : ℝ) + 1) - δ) * (r : ℝ) * (H.l : ℝ) + (2 : ℝ) ^ k ≤ δ * (H.M : ℝ) / 8 ∧
          H.Prop1 k δ ∧ H.Prop2 k τ ∧
          H.toLayeredGraph.InClassExact r ∧
          H.toLayeredGraph.toSimpleGraph.Connected ∧
          MinDegEq H.toLayeredGraph.toSimpleGraph r ∧
          DegeneracyEq H.toLayeredGraph.toSimpleGraph r ∧
          GirthAtLeast H.toLayeredGraph.toSimpleGraph g ∧
          MaxDegLe H.toLayeredGraph.toSimpleGraph C ∧
          Fintype.card H.toLayeredGraph.Vert ≤ C ^ g := by
  set s : ℝ := (r : ℝ) + 1
  set η : ℝ := δ / (32 * s ^ 2)
  set α : ℝ := s - δ
  set β : ℝ := lam * α
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs3 : 3 ≤ s := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hα_gt2 : 2 < α := by linarith
  have hβ_pos : 0 < β := mul_pos (by linarith) (by linarith)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 2 := by simp only [η]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨ka, hka⟩ := lemma_alphabet r (by omega) δ hδ0 hδ1
  obtain ⟨kb, hkb⟩ := exists_nat_gt (max (max β s) (2 * (β + 4) / η ^ 2))
  let k := max (max ka kb) 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hkr : max (max β s) (2 * (β + 4) / η ^ 2) < (k : ℝ) :=
    lt_of_lt_of_le hkb (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hβK : β < (k + 1 : ℝ) := by
    have := le_trans (le_max_left β s) (le_max_left _ (2 * (β + 4) / η ^ 2))
    linarith
  have hαK : α < (k + 1 : ℝ) := by
    have := le_trans (le_max_right β s) (le_max_left _ (2 * (β + 4) / η ^ 2))
    linarith
  have hηk : β + 4 < η ^ 2 * (k : ℝ) / 2 := by
    have h2 : 2 * (β + 4) / η ^ 2 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hkr
    rw [div_lt_iff₀ (sq_pos_of_pos hη0)] at h2; linarith
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := exists_tau_binEnt_le (k + 1 : ℝ) (δ / 16) (by positivity) (by positivity)
  obtain ⟨l₀, hl₀, hreg⟩ := lemma_regular_tendsto k hk1 η hη0 hη1 β hβ_pos hβK hηk
  set c₁ : ℝ := (δ / 32) ^ 2 / (2 * (r : ℝ) * (2 * (k + 1 : ℝ)) ^ 2)
  have hc₁ : 0 < c₁ := by positivity
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt
    (max (max (16 * β * (r : ℝ) / δ) (128 * (k + 1 : ℝ) / δ))
      (((k + 1 : ℝ) * (r : ℝ) * Real.log 2 + 1) / c₁))
  let B := max B₀ r
  have hBr : r ≤ B := le_max_right _ _
  have hB1 : 1 ≤ B := by omega
  have hBr_real : max (max (16 * β * (r : ℝ) / δ) (128 * (k + 1 : ℝ) / δ))
      (((k + 1 : ℝ) * (r : ℝ) * Real.log 2 + 1) / c₁) < (B : ℝ) :=
    lt_of_lt_of_le hB₀ (Nat.cast_le.mpr (le_max_left _ _))
  have hB_L7 : β * (r : ℝ) ≤ δ * (B : ℝ) / 16 := by
    have h : 16 * β * (r : ℝ) / δ < (B : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hBr_real
    rw [div_lt_iff₀ hδ0] at h; linarith
  have hB_drift : 2 * (k + 1 : ℝ) ≤ δ * (B : ℝ) / 64 := by
    have h : 128 * (k + 1 : ℝ) / δ < (B : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hBr_real
    rw [div_lt_iff₀ hδ0] at h; linarith
  have hB_az : (k + 1 : ℝ) * (r : ℝ) * Real.log 2 + 1 ≤ c₁ * (B : ℝ) := by
    have h : ((k + 1 : ℝ) * (r : ℝ) * Real.log 2 + 1) / c₁ < (B : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hBr_real
    rw [div_lt_iff₀ hc₁] at h; linarith
  set ν : ℝ := τ / (2 : ℝ) ^ k
  have hν_pos : 0 < ν := by positivity
  set c₂ : ℝ := ν ^ 4 / (32 * (r : ℝ) ^ 2)
  have hc₂ : 0 < c₂ := by positivity
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt ((Real.log 3 + 1) / c₂)
  let J := max J₀ 1
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hJ_az : Real.log 3 + 1 ≤ c₂ * (J : ℝ) := by
    have h : (Real.log 3 + 1) / c₂ < (J : ℝ) :=
      lt_of_lt_of_le hJ₀ (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_lt_iff₀ hc₂] at h; linarith
  let C₀ := 8 * (r + J) * B ^ 2 + 2
  let Δ := max B (r + J)
  obtain ⟨Q_real, hQ_real⟩ := exists_nat_gt
    (max (max (16 * (2 : ℝ) ^ k / δ) ((2 : ℝ) ^ k * Real.log 2 + 2))
      (max (512 * (k + 1 : ℝ) / δ) (16 * (r : ℝ) / ((J : ℝ) * ν ^ 2))))
  let Q_base := (max l₀ Q_real + 1) * (8 * C₀ + 4) * ((Δ + 1) ^ 2 + 2) + 2
  have hQb_ge2 : 2 ≤ Q_base := by omega
  have hl0_le_Qb : l₀ ≤ Q_base := by
    have h1 : l₀ ≤ max l₀ Q_real + 1 := Nat.le_succ_of_le (le_max_left _ _)
    have h2 : max l₀ Q_real + 1 ≤ (max l₀ Q_real + 1) * (8 * C₀ + 4) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : (max l₀ Q_real + 1) * (8 * C₀ + 4) ≤ (max l₀ Q_real + 1) * (8 * C₀ + 4) * ((Δ + 1) ^ 2 + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hQr_le_Qb : Q_real ≤ Q_base := by
    have h1 : Q_real ≤ max l₀ Q_real + 1 := Nat.le_succ_of_le (le_max_right _ _)
    have h2 : max l₀ Q_real + 1 ≤ (max l₀ Q_real + 1) * (8 * C₀ + 4) := Nat.le_mul_of_pos_right _ (by omega)
    have h3 : (max l₀ Q_real + 1) * (8 * C₀ + 4) ≤ (max l₀ Q_real + 1) * (8 * C₀ + 4) * ((Δ + 1) ^ 2 + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h8C0_le_Qb : 8 * C₀ ≤ Q_base := by
    have h1 : 8 * C₀ ≤ (max l₀ Q_real + 1) * (8 * C₀ + 4) :=
      (by omega : 8 * C₀ ≤ 8 * C₀ + 4).trans (Nat.le_mul_of_pos_left _ (by omega))
    have h2 : (max l₀ Q_real + 1) * (8 * C₀ + 4) ≤ (max l₀ Q_real + 1) * (8 * C₀ + 4) * ((Δ + 1) ^ 2 + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hD_le_Qb : (Δ + 1) ^ 2 ≤ Q_base := by
    have hpos : 0 < (max l₀ Q_real + 1) * (8 * C₀ + 4) := Nat.mul_pos (by omega) (by omega)
    have h1 : (Δ + 1) ^ 2 ≤ (max l₀ Q_real + 1) * (8 * C₀ + 4) * ((Δ + 1) ^ 2 + 2) :=
      (by omega : (Δ + 1) ^ 2 ≤ (Δ + 1) ^ 2 + 2).trans (Nat.le_mul_of_pos_left _ hpos)
    omega
  have hQrC0_le_Qb : (Q_real + 1) * C₀ ≤ Q_base := by
    have h1 : Q_real + 1 ≤ max l₀ Q_real + 1 := Nat.add_le_add_right (le_max_right _ _) 1
    have h2 : C₀ ≤ 8 * C₀ + 4 := by omega
    have h3 : 1 ≤ (Δ + 1) ^ 2 + 2 := by omega
    have h12 : (Q_real + 1) * C₀ ≤ (max l₀ Q_real + 1) * (8 * C₀ + 4) := Nat.mul_le_mul h1 h2
    have h123 : (Q_real + 1) * C₀ ≤ (max l₀ Q_real + 1) * (8 * C₀ + 4) * ((Δ + 1) ^ 2 + 2) :=
      h12.trans (Nat.le_mul_of_pos_right _ h3)
    omega
  let C := max Δ ((J + 2) * r * B * Q_base ^ 2 + 1)
  refine ⟨k, l₀, C, τ, hk1, hl₀, hτ0, hτ1, hαK, hβK, hτ,
    hka k (le_trans (le_max_left _ _) (le_max_left _ _)), hreg, fun g hg => ?_⟩
  let d := max g 6
  have hd6 : 6 ≤ d := le_max_right _ _
  have hdg : g ≤ d := le_max_left _ _
  have hd_le_2g : d ≤ 2 * g := by omega
  let q := Q_base ^ d
  have hq1 : 1 ≤ q := one_le_pow₀ (by omega)
  have hQb_le_q : Q_base ≤ q := le_self_pow₀ (by omega) (by omega)
  have hrB_ge4 : 4 ≤ r * B := Nat.mul_le_mul hr (show 2 ≤ B by omega)
  have hM_pos : 0 < r * B * q := Nat.mul_pos (by omega) hq1
  have hrB_ge1 : (1 : ℝ) ≤ (r : ℝ) * (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ r * B)
  have hl_ge : l₀ ≤ r * q := (hl0_le_Qb.trans hQb_le_q).trans (Nat.le_mul_of_pos_left q (by omega))
  have hL7 : β * (r : ℝ) * ((r * q : ℕ) : ℝ) + (2 : ℝ) ^ k ≤ δ * ((r * B * q : ℕ) : ℝ) / 8 := by
    have h1 : 16 * (2 : ℝ) ^ k < (q : ℝ) * δ := by
      have hq' : (Q_real : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (hQr_le_Qb.trans hQb_le_q)
      have hlt : 16 * (2 : ℝ) ^ k / δ < (Q_real : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hQ_real
      exact (div_lt_iff₀ hδ0).mp (hlt.trans_le hq')
    have h2 : 16 * (2 : ℝ) ^ k ≤ δ * ((r : ℝ) * (B : ℝ) * (q : ℝ)) := by
      calc 16 * (2 : ℝ) ^ k ≤ 1 * (δ * (q : ℝ)) := by linarith only [h1, show (q : ℝ) * δ = δ * (q : ℝ) by ring]
        _ ≤ ((r : ℝ) * (B : ℝ)) * (δ * (q : ℝ)) := mul_le_mul_of_nonneg_right hrB_ge1 (mul_nonneg hδ0.le (Nat.cast_nonneg q))
        _ = δ * ((r : ℝ) * (B : ℝ) * (q : ℝ)) := by ring
    have h3 : β * (r : ℝ) * ((r : ℝ) * (q : ℝ)) ≤ (δ * (B : ℝ) / 16) * ((r : ℝ) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hB_L7 (by positivity)
    push_cast; linarith only [h2, h3]
  have hexp_lt : ∀ x : ℝ, 2 ≤ x → Real.exp (-x) < 1 / 4 := by
    intro x hx
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos x) (by norm_num)]
    have he3 : (1 + x + x ^ 2 / 2 : ℝ) ≤ Real.exp x := by
      have := Real.sum_le_exp_of_nonneg (show 0 ≤ x by linarith only [hx]) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith only [this]
    nlinarith only [hx, he3]
  have hprob1 : (2 : ℝ) ^ ((k + 1) * (r * (r * q)) + 2 ^ k) *
      Real.exp (-((r * B * q : ℕ) : ℝ) * (δ / 32) ^ 2 / (2 * (r : ℝ) * (2 * (k + 1 : ℝ)) ^ 2)) < 1 / 4 := by
    have hpow_eq : (2 : ℝ) ^ ((k + 1) * (r * (r * q)) + 2 ^ k) =
        Real.exp ((((k + 1) * (r * (r * q)) + 2 ^ k : ℕ) : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
    rw [hpow_eq, ← Real.exp_add]
    have h2k_le : (2 : ℝ) ^ k * Real.log 2 + 2 ≤ ((r * q : ℕ) : ℝ) := by
      have h : (2 : ℝ) ^ k * Real.log 2 + 2 < (Q_real : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hQ_real
      exact h.le.trans (Nat.cast_le.mpr ((hQr_le_Qb.trans hQb_le_q).trans (Nat.le_mul_of_pos_left q (by omega))))
    have hcoef : -((r * B * q : ℕ) : ℝ) * (δ / 32) ^ 2 / (2 * (r : ℝ) * (2 * (k + 1 : ℝ)) ^ 2) =
        -(c₁ * (B : ℝ)) * ((r * q : ℕ) : ℝ) := by simp only [c₁]; push_cast; ring
    have hneg : 2 ≤ -((((k + 1) * (r * (r * q)) + 2 ^ k : ℕ) : ℝ) * Real.log 2 +
        (-((r * B * q : ℕ) : ℝ) * (δ / 32) ^ 2 / (2 * (r : ℝ) * (2 * (k + 1 : ℝ)) ^ 2))) := by
      rw [hcoef]
      have hcast : (((k + 1) * (r * (r * q)) + 2 ^ k : ℕ) : ℝ) * Real.log 2 =
          ((k + 1 : ℝ) * (r : ℝ) * Real.log 2) * ((r * q : ℕ) : ℝ) + (2 : ℝ) ^ k * Real.log 2 := by
        push_cast; ring
      rw [hcast]
      have hrq_nn : (0 : ℝ) ≤ ((r * q : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hB_az, h2k_le, hrq_nn]
    refine (Real.exp_le_exp.mpr (by linarith only [hneg])).trans_lt (hexp_lt _ hneg)
  have hprob2 : (3 : ℝ) ^ (r * B * q) *
      Real.exp (-(J : ℝ) * ((r * B * q : ℕ) : ℝ) * (τ / (2 : ℝ) ^ k) ^ 4 / (32 * (r : ℝ) ^ 2)) < 1 / 4 := by
    have hpow_eq : (3 : ℝ) ^ (r * B * q) = Real.exp (((r * B * q : ℕ) : ℝ) * Real.log 3) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
    rw [hpow_eq, ← Real.exp_add]
    have hM2 : (2 : ℝ) ≤ ((r * B * q : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((by omega : 2 ≤ r * B).trans (Nat.le_mul_of_pos_right _ hq1))
    have hcoef : -(J : ℝ) * ((r * B * q : ℕ) : ℝ) * ν ^ 4 / (32 * (r : ℝ) ^ 2) =
        -(c₂ * (J : ℝ)) * ((r * B * q : ℕ) : ℝ) := by simp only [c₂]; ring
    have hneg : 2 ≤ -(((r * B * q : ℕ) : ℝ) * Real.log 3 +
        (-(J : ℝ) * ((r * B * q : ℕ) : ℝ) * ν ^ 4 / (32 * (r : ℝ) ^ 2))) := by
      rw [hcoef]; nlinarith only [hJ_az, hM2]
    exact (Real.exp_le_exp.mpr (by linarith only [hneg])).trans_lt (hexp_lt _ hneg)
  have hM_4d : 4 * d ≤ r * B * q :=
    Nat.mul_le_mul hrB_ge4 (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hQb_ge2 d)).le
  obtain ⟨π₀, hp1₀, hp2₀, hsc₀⟩ := cfg_exists_initial hr hBr hJ1 hq1 hM_4d hδ0 hτ0 hprob1 hprob2
  have hroom : d * scCount (d := d) π₀ + (max B (r + J) + 1) ^ (d + 1) < r * B * q := by
    have h1 : d * scCount (d := d) π₀ ≤ d * (4 * C₀ ^ d) := Nat.mul_le_mul_left d hsc₀
    have h2 : d * (4 * C₀ ^ d) ≤ (8 * C₀) ^ d := by
      calc d * (4 * C₀ ^ d) = (4 * d) * C₀ ^ d := by ring
        _ ≤ 8 ^ d * C₀ ^ d := Nat.mul_le_mul_right _ (by
            have h := Nat.lt_two_pow_self (n := d)
            have h8 : 2 ^ d * 4 ≤ 8 ^ d := by
              rw [show 8 = 2 * 4 by rfl, mul_pow]
              exact Nat.mul_le_mul_left _ (le_self_pow₀ (by omega) (by omega))
            omega)
        _ = (8 * C₀) ^ d := (Nat.mul_pow _ _ _).symm
    have h3 : (Δ + 1) ^ (d + 1) ≤ ((Δ + 1) ^ 2) ^ d := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (8 * C₀) ^ d ≤ q := Nat.pow_le_pow_left h8C0_le_Qb d
    have h5 : ((Δ + 1) ^ 2) ^ d ≤ q := Nat.pow_le_pow_left hD_le_Qb d
    have h3' : (max B (r + J) + 1) ^ (d + 1) ≤ ((Δ + 1) ^ 2) ^ d := h3
    have h6 : 4 * q ≤ r * B * q := Nat.mul_le_mul_right q hrB_ge4
    omega
  obtain ⟨π₁, hg₁, hp1₁, hp2₁⟩ := eliminate_short_cycles (k := k) (by omega) hB1 hd6 π₀ hroom
  obtain ⟨π₂, hconn₂, hg₂, hw₂, hp1₂⟩ := merge_components (k := k) hr hBr hq1 hd6 π₁ hg₁
  have hg₂_6 : GirthAtLeast (cfgGraph π₂) 6 := fun _ p hp => le_trans hd6 (hg₂ p hp)
  have hg₂_g : GirthAtLeast (cfgGraph π₂) g := fun _ p hp => le_trans hdg (hg₂ p hp)
  let H := cfgToStructure π₂ hg₂_6
  have hiso := cfgIso π₂
  have hQ_C0 : Q_real * C₀ ^ d ≤ q := by
    calc Q_real * C₀ ^ d ≤ (Q_real + 1) ^ d * C₀ ^ d :=
          Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (le_self_pow₀ (by omega) (by omega)))
      _ = ((Q_real + 1) * C₀) ^ d := (Nat.mul_pow _ _ _).symm
      _ ≤ Q_base ^ d := Nat.pow_le_pow_left hQrC0_le_Qb d
  have hdeg_iso : ∀ x : CfgVert r J q B,
      (H.toLayeredGraph.toSimpleGraph.neighborSet (hiso x)).ncard =
      ((cfgGraph π₂).neighborSet x).ncard := fun x => by
    change ((cfgLayered π₂).toSimpleGraph.neighborSet (hiso x)).ncard = _
    have hs : (cfgLayered π₂).toSimpleGraph.neighborSet (hiso x) =
        hiso '' (cfgGraph π₂).neighborSet x := by
      ext y; constructor
      · intro hy
        refine ⟨hiso.symm y, hiso.map_rel_iff.mp (by rwa [hiso.apply_symm_apply]), hiso.apply_symm_apply y⟩
      · rintro ⟨z, hz, rfl⟩; exact hiso.map_rel_iff.mpr hz
    rw [hs]; exact Set.ncard_image_of_injective _ hiso.injective
  have hmin_ge : ∀ y : H.toLayeredGraph.Vert, r ≤ (H.toLayeredGraph.toSimpleGraph.neighborSet y).ncard := fun y => by
    rw [← hiso.apply_symm_apply y, hdeg_iso]
    rcases hiso.symm y with v | (⟨i, x⟩ | ⟨j, w⟩)
    · rw [cfg_deg_v]; omega
    · rw [cfg_deg_p hB1]; exact hBr
    · rw [cfg_deg_w (by omega)]
  refine ⟨H, hl_ge, hM_pos, hL7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Prop1
    intro a f
    have hMpos : (0 : ℝ) < ((r * B * q : ℕ) : ℝ) := Nat.cast_pos.mpr hM_pos
    change cfgProp1Sum π₂ a f / ((r * B * q : ℕ) : ℝ) ≤ _
    rw [div_le_iff₀ hMpos]
    have h1 := hp1₀ a f
    have h2 := hp1₁ a f
    have h3 := hp1₂ a f
    have hsc_r : (scCount (d := d) π₀ : ℝ) ≤ 4 * (C₀ : ℝ) ^ d := by exact_mod_cast hsc₀
    have hdrift1 : 8 * (k + 1 : ℝ) * (C₀ : ℝ) ^ d ≤ ((r * B * q : ℕ) : ℝ) * (δ / 64) := by
      have hQr : 512 * (k + 1 : ℝ) / δ < (Q_real : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hQ_real
      rw [div_lt_iff₀ hδ0] at hQr
      have hQC : (Q_real : ℝ) * (C₀ : ℝ) ^ d ≤ (q : ℝ) := by exact_mod_cast hQ_C0
      have hC0_nn : (0 : ℝ) ≤ (C₀ : ℝ) ^ d := by positivity
      have hall : 512 * (k + 1 : ℝ) * (C₀ : ℝ) ^ d ≤ (r : ℝ) * (B : ℝ) * (q : ℝ) * δ := by
        calc 512 * (k + 1 : ℝ) * (C₀ : ℝ) ^ d
            ≤ (Q_real : ℝ) * δ * (C₀ : ℝ) ^ d := mul_le_mul_of_nonneg_right hQr.le hC0_nn
          _ = ((Q_real : ℝ) * (C₀ : ℝ) ^ d) * δ := by ring
          _ ≤ (q : ℝ) * δ := mul_le_mul_of_nonneg_right hQC hδ0.le
          _ = 1 * ((q : ℝ) * δ) := (one_mul _).symm
          _ ≤ ((r : ℝ) * (B : ℝ)) * ((q : ℝ) * δ) := mul_le_mul_of_nonneg_right hrB_ge1 (mul_nonneg (Nat.cast_nonneg q) hδ0.le)
          _ = (r : ℝ) * (B : ℝ) * (q : ℝ) * δ := by ring
      push_cast; linarith only [hall]
    have hdrift2 : 2 * (k + 1 : ℝ) * ((r * q : ℕ) : ℝ) ≤ ((r * B * q : ℕ) : ℝ) * (δ / 64) := by
      push_cast; have hrq : (0 : ℝ) ≤ (r : ℝ) * (q : ℝ) := by positivity
      nlinarith only [hB_drift, hrq]
    have hk_nn : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
    change cfgProp1Sum π₂ a f ≤
      ((∑ t : Fin r → Fin (r * q), selectorPhi f (fun i => a i (t i))) / ((r * q : ℕ) : ℝ) ^ r + δ / 16) *
        ((r * B * q : ℕ) : ℝ)
    nlinarith only [h1, h2, h3, hsc_r, hdrift1, hdrift2, hk_nn]
  · -- Prop2
    refine prop2_of_pos_count π₂ hg₂_6 fun A A' hd hA hA' => ?_
    have h0 := hp2₀ A A' hd hA hA'
    have h1 := hp2₁ A A'
    have h2 : cfgProp2Count π₂ A A' = cfgProp2Count π₁ A A' := by
      unfold cfgProp2Count; congr 1; ext w; rw [Finset.mem_filter, Finset.mem_filter]; simp [hw₂]
    have hsc_r : (scCount (d := d) π₀ : ℝ) ≤ 4 * (C₀ : ℝ) ^ d := by exact_mod_cast hsc₀
    have hQr : 16 * (r : ℝ) / ((J : ℝ) * ν ^ 2) < (Q_real : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hQ_real
    rw [div_lt_iff₀ (by positivity)] at hQr
    have hQC : (Q_real : ℝ) * (C₀ : ℝ) ^ d ≤ (q : ℝ) := by exact_mod_cast hQ_C0
    have hC0_pos : (0 : ℝ) < (C₀ : ℝ) ^ d := by
      have : 1 ≤ C₀ := by simp only [C₀]; omega
      positivity
    have hdrift : 8 * (C₀ : ℝ) ^ d < (J : ℝ) * ((r * B * q : ℕ) : ℝ) * ν ^ 2 / (2 * (r : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      have hJν : 0 < (J : ℝ) * ν ^ 2 := by positivity
      have ha : 16 * (r : ℝ) * (C₀ : ℝ) ^ d < (Q_real : ℝ) * (C₀ : ℝ) ^ d * ((J : ℝ) * ν ^ 2) := by
        calc 16 * (r : ℝ) * (C₀ : ℝ) ^ d
            < (Q_real : ℝ) * ((J : ℝ) * ν ^ 2) * (C₀ : ℝ) ^ d := mul_lt_mul_of_pos_right hQr hC0_pos
          _ = (Q_real : ℝ) * (C₀ : ℝ) ^ d * ((J : ℝ) * ν ^ 2) := by ring
      have hb : (Q_real : ℝ) * (C₀ : ℝ) ^ d * ((J : ℝ) * ν ^ 2) ≤ (q : ℝ) * ((J : ℝ) * ν ^ 2) :=
        mul_le_mul_of_nonneg_right hQC hJν.le
      have hc : (q : ℝ) * ((J : ℝ) * ν ^ 2) ≤ (r : ℝ) * (B : ℝ) * (q : ℝ) * ((J : ℝ) * ν ^ 2) := by
        have hqJ : 0 ≤ (q : ℝ) * ((J : ℝ) * ν ^ 2) := mul_nonneg (Nat.cast_nonneg q) hJν.le
        nlinarith only [hrB_ge1, hqJ]
      push_cast; linarith only [ha, hb, hc]
    have hpos_r : (0 : ℝ) < ((cfgProp2Count π₂ A A' : ℕ) : ℝ) := by
      change (J : ℝ) * ((r * B * q : ℕ) : ℝ) * ν ^ 2 / (2 * (r : ℝ)) ≤ _ at h0
      rw [h2]; linarith only [h0, h1, hsc_r, hdrift]
    exact Nat.cast_pos.mp hpos_r
  · -- InClassExact r
    intro i; fin_cases i
    · intro w
      change (Finset.univ.image fun i' : Fin r => finProdFinEquiv (i', cfgPOwner (π₂ (Sum.inl i') w))).card = r
      rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj (finProdFinEquiv.injective hab)).1)]
      exact Fintype.card_fin r
    · intro w
      exact cfg_card_wNbrs (by omega) π₂ (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2
  · -- Connected
    exact hiso.connected_iff.mp hconn₂
  · -- MinDegEq r
    exact ⟨hmin_ge, hiso (Sum.inr (Sum.inr (⟨0, hJ1⟩, ⟨0, Nat.mul_pos hB1 hq1⟩))), by
      rw [hdeg_iso, cfg_deg_w (by omega)]⟩
  · -- DegeneracyEq r
    refine ⟨cfg_isDegenerate H.toLayeredGraph fun i w => ?_, fun r' hr' hdeg => ?_⟩
    · revert w; fin_cases i
      · intro w
        change (Finset.univ.image fun i' : Fin r => finProdFinEquiv (i', cfgPOwner (π₂ (Sum.inl i') w))).card ≤ r
        rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj (finProdFinEquiv.injective hab)).1)]
        exact (Fintype.card_fin r).le
      · intro w
        exact (cfg_card_wNbrs (by omega) π₂ (finProdFinEquiv.symm w).1 (finProdFinEquiv.symm w).2).le
    · obtain ⟨y, _, hy⟩ := hdeg Finset.univ ⟨⟨1, ⟨0, hM_pos⟩⟩, Finset.mem_univ _⟩
      simp only [Finset.coe_univ, Set.inter_univ] at hy
      have := hmin_ge y
      omega
  · -- GirthAtLeast g
    change ∀ (y : (cfgLayered π₂).Vert) (p : (cfgLayered π₂).toSimpleGraph.Walk y y), p.IsCycle → g ≤ p.length
    intro y p hp
    have hcyc : (p.map hiso.symm.toHom).IsCycle :=
      ⟨⟨by rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_map]
           exact hp.isTrail.edges_nodup.map (Sym2.map.injective hiso.symm.injective),
        fun h => hp.ne_nil (by cases p with | nil => rfl | cons _ _ => cases h)⟩,
       by rw [SimpleGraph.Walk.support_map, ← List.map_tail]
          exact hp.support_nodup.map hiso.symm.injective⟩
    have h := hg₂_g _ hcyc
    simpa only [SimpleGraph.Walk.length_map] using h
  · -- MaxDegLe C
    intro y
    rw [← hiso.apply_symm_apply y, hdeg_iso]
    exact (cfg_maxDegLe (by omega) hB1 π₂ _).trans (le_max_left _ _)
  · -- card Vert ≤ C ^ g
    change Fintype.card (cfgLayered π₂).Vert ≤ C ^ g
    rw [← Fintype.card_congr hiso.toEquiv]
    have hc : Fintype.card (CfgVert r J q B) ≤ (J + 2) * r * B * Q_base ^ d := by
      simp only [CfgVert, CfgOuter, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : r * (r * q) ≤ r * B * q := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left r (Nat.mul_le_mul_right q hBr)
      have h2 : J * (B * q) ≤ J * (r * B * q) :=
        Nat.mul_le_mul_left J (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega))
      have hsum : r * B * q + (r * B * q + J * (r * B * q)) = (J + 2) * r * B * Q_base ^ d := by simp only [q]; ring
      omega
    have hcoef_ge1 : 1 ≤ (J + 2) * r * B :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hB1
    calc Fintype.card (CfgVert r J q B) ≤ (J + 2) * r * B * Q_base ^ (2 * g) :=
          hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd_le_2g))
      _ = (J + 2) * r * B * (Q_base ^ 2) ^ g := by rw [pow_mul]
      _ ≤ ((J + 2) * r * B * Q_base ^ 2) ^ g := by
          rw [mul_pow]; exact Nat.mul_le_mul_right _ (le_self_pow₀ hcoef_ge1 (by omega))
      _ ≤ C ^ g := Nat.pow_le_pow_left (by omega) g

/-- Lower bound for asymmetric rectangular bipartite hosts (used for Corollary 7 in `Extra.lean`). -/
theorem exists_lower_lr_for_rect (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε)
    (lam : ℝ) (hlam : 1 ≤ lam) :
    ∃ C : ℕ, ∀ g : ℕ, 3 ≤ g →
      ∃ H : StructureL_r r,
        1 ≤ H.M ∧
        H.toLayeredGraph.InClassExact r ∧
        H.toLayeredGraph.toSimpleGraph.Connected ∧
        MinDegEq H.toLayeredGraph.toSimpleGraph r ∧
        DegeneracyEq H.toLayeredGraph.toSimpleGraph r ∧
        GirthAtLeast H.toLayeredGraph.toSimpleGraph g ∧
        MaxDegLe H.toLayeredGraph.toSimpleGraph C ∧
        Fintype.card H.toLayeredGraph.Vert ≤ C ^ g ∧
        ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∃ G : BipGraph (Fin ⌊(N : ℝ) ^ lam⌋₊) (Fin N),
            c * (N : ℝ) ^ (lam + 1 - 1 / ((r : ℝ) + 1) - ε) ≤ (G.edgeCount : ℝ) ∧
            ¬ ∃ φ : H.toLayeredGraph.toSimpleGraph.Copy G.toSimpleGraph,
              IsOrientedL_rCopy H G φ := by
  let δ := min (1 / 4) ε
  have hδ0 : 0 < δ := lt_min (by norm_num) hε
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_right _ _
  set s : ℝ := (r : ℝ) + 1
  set α : ℝ := s - δ
  set β : ℝ := lam * α
  have hs3 : 3 ≤ s := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hα_pos : 0 < α := by linarith
  have hβ_pos : 0 < β := mul_pos (by linarith) hα_pos
  have hinv_diff : 1 / α ≤ 1 / s + ε := by
    rw [show 1 / s + ε = (1 + s * ε) / s by field_simp, div_le_div_iff₀ hα_pos (by linarith)]
    have hsα : 1 ≤ s * α := by nlinarith
    have hprod : δ ≤ s * α * ε := by nlinarith
    nlinarith [show α = s - δ from rfl]
  obtain ⟨k, l₀, C, τ, _, hl₀, hτ0, hτ1, hαK, hβK, hτ, hk_alpha, hreg, hgood⟩ :=
    exists_good_lr_graph r hr δ hδ0 hδ1 lam hlam
  refine ⟨C, fun g hg => ?_⟩
  obtain ⟨H, hl, hM, hL7, hp1, hp2, hexact, hconn, hmin, hdeg, hgirth, hmax, hcard⟩ := hgood g hg
  obtain ⟨m₀, hm₀⟩ := exists_clean_thinned_host r k (by omega) δ β τ hδ0 hδ1 hβ_pos hβK hαK
    hτ0 hτ1 hτ hk_alpha H (le_trans hl₀ hl) hM (hreg H.l hl) hL7 hp1 hp2
  refine ⟨H, hM, hexact, hconn, hmin, hdeg, hgirth, hmax, hcard, ?_⟩
  set γ : ℝ := lam + 1 - 1 / α
  have hγ_pos : 0 < γ := by
    have : 1 / α ≤ 1 / 2 := by rw [div_le_div_iff₀ hα_pos (by norm_num)]; linarith
    linarith
  refine ⟨(1 / 2 : ℝ) * (4 * (2 : ℝ) ^ α) ^ (-γ), by positivity,
    max 1 (⌈4 * (2 : ℝ) ^ (α * (m₀ : ℝ))⌉₊), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge : 4 * (2 : ℝ) ^ (α * (m₀ : ℝ)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hN))
  let m := ⌊Real.logb 2 ((N : ℝ) / 4) / α⌋₊
  have hm_ge : m₀ ≤ m := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hα_pos, Real.le_logb_iff_rpow_le (by norm_num) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (α * (m₀ : ℝ)) by positivity]), mul_comm]
    linarith
  have hm_le : 4 * (2 : ℝ) ^ (α * (m : ℝ)) ≤ (N : ℝ) := by
    have h1 : (m : ℝ) ≤ Real.logb 2 ((N : ℝ) / 4) / α := Nat.floor_le (by
      have : 0 ≤ α * (m₀ : ℝ) := by positivity
      have hge1 : (1 : ℝ) ≤ (N : ℝ) / 4 := by
        have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) this; linarith
      exact div_nonneg (Real.logb_nonneg (by norm_num) hge1) hα_pos.le)
    rw [le_div_iff₀ hα_pos, Real.le_logb_iff_rpow_le (by norm_num) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (α * (m₀ : ℝ)) by positivity]), mul_comm] at h1
    linarith
  have hm_lt : (N : ℝ) < 4 * (2 : ℝ) ^ (α * ((m : ℝ) + 1)) := by
    have h1 : Real.logb 2 ((N : ℝ) / 4) / α < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hα_pos, Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (α * (m₀ : ℝ)) by positivity]), mul_comm] at h1
    linarith
  obtain ⟨SX, SY, hord, hno, _⟩ := hm₀ m hm_ge
  have hX_le : Fintype.card { u : Fin m → Alpha k // SX u = true } ≤ ⌊(N : ℝ) ^ lam⌋₊ := by
    rw [Fintype.card_subtype]
    refine Nat.le_floor ?_
    have h2 : ((Finset.univ.filter fun u : Fin m → Alpha k => SX u = true).card : ℝ) ≤
        2 * (2 : ℝ) ^ (β * (m : ℝ)) := hord.2.1
    calc _ ≤ 2 * ((2 : ℝ) ^ (α * (m : ℝ))) ^ lam := by
          rwa [← Real.rpow_mul (by norm_num), show α * (m : ℝ) * lam = β * (m : ℝ) by simp only [β]; ring]
      _ ≤ 2 * ((N : ℝ) / 4) ^ lam := by
          gcongr; linarith
      _ = (2 / (4 : ℝ) ^ lam) * (N : ℝ) ^ lam := by
          rw [Real.div_rpow (Nat.cast_nonneg N) (by norm_num)]; ring
      _ ≤ 1 * (N : ℝ) ^ lam := by
          gcongr
          rw [div_le_one (by positivity)]
          have : (4 : ℝ) ≤ (4 : ℝ) ^ lam := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hlam
          linarith
      _ = (N : ℝ) ^ lam := one_mul _
  have hY_le : Fintype.card { v : Fin m → Alpha k // SY v = true } ≤ N := by
    rw [Fintype.card_subtype]
    exact Nat.cast_le.mp (hord.2.2.2.1.trans (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (α * (m : ℝ)) by positivity]))
  let eX : { u : Fin m → Alpha k // SX u = true } ↪ Fin ⌊(N : ℝ) ^ lam⌋₊ :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hX_le)
  let eY : { v : Fin m → Alpha k // SY v = true } ↪ Fin N :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hY_le)
  let G : BipGraph (Fin ⌊(N : ℝ) ^ lam⌋₊) (Fin N) :=
    ⟨fun a b => ∃ u v, eX u = a ∧ eY v = b ∧ wordAdj u.1 v.1⟩
  refine ⟨G, ?_, ?_⟩
  · have he_eq : G.edgeCount = (thinnedProductGraph SX SY).edgeCount := by
      unfold BipGraph.edgeCount
      symm
      refine Set.ncard_congr (fun p _ => (eX p.1, eY p.2)) ?_ ?_ ?_
      · intro p hp; exact ⟨p.1, p.2, rfl, rfl, hp⟩
      · intro p₁ p₂ _ _ h; exact Prod.ext (eX.injective (Prod.mk.inj h).1) (eY.injective (Prod.mk.inj h).2)
      · rintro ⟨a, b⟩ ⟨u, v, rfl, rfl, hadj⟩; exact ⟨(u, v), hadj, rfl⟩
    rw [he_eq]
    have hlow : (N : ℝ) / (4 * (2 : ℝ) ^ α) ≤ (2 : ℝ) ^ (α * (m : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      rw [show α * ((m : ℝ) + 1) = α * (m : ℝ) + α by ring, Real.rpow_add (by norm_num)] at hm_lt
      linarith
    have hpow_ge : (4 * (2 : ℝ) ^ α) ^ (-γ) * (N : ℝ) ^ γ ≤ (2 : ℝ) ^ ((α + β - 1) * (m : ℝ)) := by
      have heq : (2 : ℝ) ^ ((α + β - 1) * (m : ℝ)) = ((2 : ℝ) ^ (α * (m : ℝ))) ^ γ := by
        rw [← Real.rpow_mul (by norm_num)]; congr 1
        simp only [γ, β]; field_simp; ring
      rw [heq]
      calc (4 * (2 : ℝ) ^ α) ^ (-γ) * (N : ℝ) ^ γ
          = ((N : ℝ) / (4 * (2 : ℝ) ^ α)) ^ γ := by
            rw [Real.div_rpow (Nat.cast_nonneg N) (by positivity), Real.rpow_neg (by positivity),
              inv_mul_eq_div]
        _ ≤ ((2 : ℝ) ^ (α * (m : ℝ))) ^ γ := Real.rpow_le_rpow (by positivity) hlow hγ_pos.le
    have hexp_ge : (N : ℝ) ^ (lam + 1 - 1 / s - ε) ≤ (N : ℝ) ^ γ :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN1) (by simp only [γ]; linarith)
    have h1 := hord.2.2.2.2
    nlinarith [show (0 : ℝ) < (4 * (2 : ℝ) ^ α) ^ (-γ) by positivity]
  · rintro ⟨φ, hori⟩
    have hmem : ∀ z : H.toLayeredGraph.Vert,
        ∃ w : { u : Fin m → Alpha k // SX u = true } ⊕ { v : Fin m → Alpha k // SY v = true },
          Sum.map eX eY w = φ z := by
      intro z
      have hpos : 0 < (H.toLayeredGraph.toSimpleGraph.neighborSet z).ncard := by
        have := hmin.1 z; omega
      obtain ⟨z', hz'⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
      have hadj := φ.toHom.map_rel' hz'
      change G.toSimpleGraph.Adj (φ z) (φ z') at hadj
      cases hzφ : φ z with
      | inl a =>
        cases hz'φ : φ z' with
        | inl b => rw [hzφ, hz'φ] at hadj; exact hadj.elim
        | inr b =>
          rw [hzφ, hz'φ] at hadj
          rcases hadj with ⟨u, _, rfl, _, _⟩
          exact ⟨Sum.inl u, rfl⟩
      | inr b =>
        cases hz'φ : φ z' with
        | inl a =>
          rw [hzφ, hz'φ] at hadj
          rcases hadj with ⟨_, v, _, rfl, _⟩
          exact ⟨Sum.inr v, rfl⟩
        | inr a => rw [hzφ, hz'φ] at hadj; exact hadj.elim
    let ψ : H.toLayeredGraph.Vert →
        { u : Fin m → Alpha k // SX u = true } ⊕ { v : Fin m → Alpha k // SY v = true } :=
      fun z => Classical.choose (hmem z)
    refine hno ⟨{ toHom :=
                    { toFun := ψ
                      map_rel' := by
                        intro z₁ z₂ hadj
                        have h := φ.toHom.map_rel' hadj
                        change G.toSimpleGraph.Adj (φ z₁) (φ z₂) at h
                        rw [← Classical.choose_spec (hmem z₁), ← Classical.choose_spec (hmem z₂)] at h
                        change G.toSimpleGraph.Adj (Sum.map eX eY (ψ z₁)) (Sum.map eX eY (ψ z₂)) at h
                        cases h1 : ψ z₁ with
                        | inl u₁ =>
                          cases h2 : ψ z₂ with
                          | inl u₂ => simp [h1, h2, G, BipGraph.toSimpleGraph] at h
                          | inr v₂ =>
                            simp only [h1, h2, Sum.map_inl, Sum.map_inr, G, BipGraph.toSimpleGraph] at h
                            rcases h with ⟨u, v, hu, hv, had⟩
                            change wordAdj u₁.1 v₂.1
                            rw [← eX.injective hu, ← eY.injective hv]; exact had
                        | inr v₁ =>
                          cases h2 : ψ z₂ with
                          | inl u₂ =>
                            simp only [h1, h2, Sum.map_inl, Sum.map_inr, G, BipGraph.toSimpleGraph] at h
                            rcases h with ⟨u, v, hu, hv, had⟩
                            change wordAdj u₂.1 v₁.1
                            rw [← eX.injective hu, ← eY.injective hv]; exact had
                          | inr v₂ => simp [h1, h2, G, BipGraph.toSimpleGraph] at h }
                  injective' := by
                    intro z₁ z₂ heq
                    refine φ.injective ?_
                    change φ z₁ = φ z₂
                    rw [← Classical.choose_spec (hmem z₁), ← Classical.choose_spec (hmem z₂)]
                    exact congrArg (Sum.map eX eY) heq }, ?_⟩
    intro z
    have h := hori z
    have hsp : Sum.map eX eY (ψ z) = φ z := Classical.choose_spec (hmem z)
    rw [← hsp] at h
    split_ifs at h ⊢
    · cases h1 : ψ z with
      | inl a => exact ⟨a, h1⟩
      | inr b => rcases h with ⟨_, hab⟩; rw [h1] at hab; cases hab
    · cases h1 : ψ z with
      | inl a => rcases h with ⟨_, hab⟩; rw [h1] at hab; cases hab
      | inr b => exact ⟨b, h1⟩

/-- Theorem 2: for each `r ≥ 2` and `ε > 0`, there is `C = C(r, ε)` such that every girth `g ≥ 3`
    is attained by a connected 3-layer graph `H` with exact `r` parents per vertex outside `L_0`,
    minimum degree and degeneracy `r`, maximum degree at most `C`, order at most `C ^ g`, and
    `ex(n, H) = Ω_H(n ^ (2 - 1 / (r + 1) - ε))`. -/
theorem theorem_lower (r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℕ, ∀ g : ℕ, 3 ≤ g →
      ∃ H : LayeredGraph 2,
        H.InClassExact r ∧
        H.toSimpleGraph.Connected ∧
        MinDegEq H.toSimpleGraph r ∧
        DegeneracyEq H.toSimpleGraph r ∧
        GirthAtLeast H.toSimpleGraph g ∧
        MaxDegLe H.toSimpleGraph C ∧
        Fintype.card H.Vert ≤ C ^ g ∧
        ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          c * (n : ℝ) ^ (2 - 1 / ((r : ℝ) + 1) - ε) ≤
            (extremalNumber n H.toSimpleGraph : ℝ) := by
  let δ := min (1 / 4) ε
  have hδ0 : 0 < δ := lt_min (by norm_num) hε
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_right _ _
  set s : ℝ := (r : ℝ) + 1
  set α : ℝ := s - δ
  have hs3 : 3 ≤ s := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hα_pos : 0 < α := by linarith
  have hinv_diff : 1 / α ≤ 1 / s + ε := by
    rw [show 1 / s + ε = (1 + s * ε) / s by field_simp, div_le_div_iff₀ hα_pos (by linarith)]
    have hsα : 1 ≤ s * α := by nlinarith
    have hprod : δ ≤ s * α * ε := by nlinarith
    nlinarith [show α = s - δ from rfl]
  obtain ⟨k, l₀, C, τ, _, hl₀, hτ0, hτ1, hαK, _, hτ, hk_alpha, hreg, hgood⟩ :=
    exists_good_lr_graph r hr δ hδ0 hδ1 1 le_rfl
  simp only [one_mul] at hreg hgood
  refine ⟨C, fun g hg => ?_⟩
  obtain ⟨H, hl, hM, hL7, hp1, hp2, hexact, hconn, hmin, hdeg, hgirth, hmax, hcard⟩ := hgood g hg
  obtain ⟨m₀, hm₀⟩ := exists_clean_thinned_host r k (by omega) δ α τ hδ0 hδ1 hα_pos hαK hαK
    hτ0 hτ1 hτ hk_alpha H (le_trans hl₀ hl) hM (hreg H.l hl) hL7 hp1 hp2
  set γ : ℝ := 2 - 1 / α
  have hγ_pos : 0 < γ := by
    have : 1 / α ≤ 1 / 2 := by rw [div_le_div_iff₀ hα_pos (by norm_num)]; linarith
    linarith
  refine ⟨H.toLayeredGraph, hexact, hconn, hmin, hdeg, hgirth, hmax, hcard,
    (1 / 2 : ℝ) * (4 * (2 : ℝ) ^ α) ^ (-γ), by positivity,
    max 1 (⌈4 * (2 : ℝ) ^ (α * (m₀ : ℝ))⌉₊), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge : 4 * (2 : ℝ) ^ (α * (m₀ : ℝ)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
  let m := ⌊Real.logb 2 ((n : ℝ) / 4) / α⌋₊
  have hm_ge : m₀ ≤ m := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hα_pos, Real.le_logb_iff_rpow_le (by norm_num) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (α * (m₀ : ℝ)) by positivity]), mul_comm]
    linarith
  have hm_le : 4 * (2 : ℝ) ^ (α * (m : ℝ)) ≤ (n : ℝ) := by
    have h1 : (m : ℝ) ≤ Real.logb 2 ((n : ℝ) / 4) / α := Nat.floor_le (by
      have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (show 0 ≤ α * (m₀ : ℝ) by positivity)
      exact div_nonneg (Real.logb_nonneg (by norm_num) (by linarith)) hα_pos.le)
    rw [le_div_iff₀ hα_pos, Real.le_logb_iff_rpow_le (by norm_num) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (α * (m₀ : ℝ)) by positivity]), mul_comm] at h1
    linarith
  have hm_lt : (n : ℝ) < 4 * (2 : ℝ) ^ (α * ((m : ℝ) + 1)) := by
    have h1 : Real.logb 2 ((n : ℝ) / 4) / α < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hα_pos, Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith [show (0 : ℝ) < (2 : ℝ) ^ (α * (m₀ : ℝ)) by positivity]), mul_comm] at h1
    linarith
  obtain ⟨SX, SY, hord, _, hfree_fn⟩ := hm₀ m hm_ge
  have hfree0 := hfree_fn rfl hconn
  let V0 := { u : Fin m → Alpha k // SX u = true } ⊕ { v : Fin m → Alpha k // SY v = true }
  have hV_le : Fintype.card V0 ≤ n := by
    simp only [V0, Fintype.card_sum]
    refine Nat.cast_le (α := ℝ).mp ?_
    rw [Nat.cast_add]
    have hx : (Fintype.card { u : Fin m → Alpha k // SX u = true } : ℝ) ≤ 2 * (2 : ℝ) ^ (α * (m : ℝ)) := by
      rw [Fintype.card_subtype]
      have h1 : ((Finset.univ.filter fun u : Fin m → Alpha k => SX u = true).card : ℝ) ≤
          2 * (2 : ℝ) ^ (α * (m : ℝ)) := hord.2.1
      exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card fun u hu => by
        simpa only [Finset.mem_filter] using hu)).trans h1
    have hy : (Fintype.card { v : Fin m → Alpha k // SY v = true } : ℝ) ≤ 2 * (2 : ℝ) ^ (α * (m : ℝ)) := by
      rw [Fintype.card_subtype]
      have h2 : ((Finset.univ.filter fun v : Fin m → Alpha k => SY v = true).card : ℝ) ≤
          2 * (2 : ℝ) ^ (α * (m : ℝ)) := hord.2.2.2.1
      exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card fun v hv => by
        simpa only [Finset.mem_filter] using hv)).trans h2
    linarith only [hx, hy, hm_le]
  let emb : V0 ↪ Fin n := (Fintype.equivFin V0).toEmbedding.trans (Fin.castLEEmb hV_le)
  let G0 : SimpleGraph V0 := (thinnedProductGraph SX SY).toSimpleGraph
  let G : SimpleGraph (Fin n) :=
    { Adj := fun a b => ∃ x y : V0, emb x = a ∧ emb y = b ∧ G0.Adj x y
      symm := ⟨by rintro a b ⟨x, y, rfl, rfl, h⟩; exact ⟨y, x, rfl, rfl, h.symm⟩⟩
      loopless := ⟨by rintro a ⟨x, y, rfl, heq, h⟩; exact G0.loopless.irrefl x (emb.injective heq ▸ h)⟩ }
  have hG_free : IsHFree H.toLayeredGraph.toSimpleGraph G := by
    rw [IsHFree, isEmpty_iff]
    intro φ
    have hmem : ∀ z : H.toLayeredGraph.Vert, ∃ x : V0, emb x = φ z := by
      intro z
      have hpos : (H.toLayeredGraph.toSimpleGraph.neighborSet z).ncard ≠ 0 := by
        have := hmin.1 z; omega
      obtain ⟨z', hz'⟩ := Set.nonempty_of_ncard_ne_zero hpos
      have hadj := φ.toHom.map_rel' hz'
      change G.Adj (φ z) (φ z') at hadj
      rcases hadj with ⟨x, _, hx, _, _⟩
      exact ⟨x, hx⟩
    refine hfree0.false
      { toHom :=
          { toFun := fun z => Classical.choose (hmem z)
            map_rel' := by
              intro z₁ z₂ hadj
              have h := φ.toHom.map_rel' hadj
              change G.Adj (φ z₁) (φ z₂) at h
              rcases h with ⟨x, y, hx, hy, hxy⟩
              rw [← Classical.choose_spec (hmem z₁)] at hx
              rw [← Classical.choose_spec (hmem z₂)] at hy
              rwa [← emb.injective hx, ← emb.injective hy] }
        injective' := fun z₁ z₂ heq => φ.injective (by
          change φ z₁ = φ z₂
          rw [← Classical.choose_spec (hmem z₁), ← Classical.choose_spec (hmem z₂)]
          exact congrArg emb heq) }
  have hG_edges : (thinnedProductGraph SX SY).edgeCount ≤ G.edgeSet.ncard := by
    unfold BipGraph.edgeCount
    refine Set.ncard_le_ncard_of_injOn (fun p => s(emb (Sum.inl p.1), emb (Sum.inr p.2))) ?_ ?_ (Set.toFinite _)
    · intro p hp
      exact ⟨Sum.inl p.1, Sum.inr p.2, rfl, rfl, hp⟩
    · intro p₁ _ p₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj (emb.injective h1)) (Sum.inr.inj (emb.injective h2))
      · cases emb.injective h1
  have hex_ge : G.edgeSet.ncard ≤ extremalNumber n H.toLayeredGraph.toSimpleGraph := by
    refine le_csSup ?_ ⟨G, hG_free, rfl⟩
    refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro _ ⟨G', _, rfl⟩
    exact (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq ((Set.ncard_univ _).trans Nat.card_eq_fintype_card)
  have hlow : (n : ℝ) / (4 * (2 : ℝ) ^ α) ≤ (2 : ℝ) ^ (α * (m : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    rw [show α * ((m : ℝ) + 1) = α * (m : ℝ) + α by ring, Real.rpow_add (by norm_num)] at hm_lt
    linarith
  have hpow_ge : (4 * (2 : ℝ) ^ α) ^ (-γ) * (n : ℝ) ^ γ ≤ (2 : ℝ) ^ ((α + α - 1) * (m : ℝ)) := by
    have heq : (2 : ℝ) ^ ((α + α - 1) * (m : ℝ)) = ((2 : ℝ) ^ (α * (m : ℝ))) ^ γ := by
      rw [← Real.rpow_mul (by norm_num)]; congr 1
      simp only [γ]; field_simp; ring
    rw [heq]
    calc (4 * (2 : ℝ) ^ α) ^ (-γ) * (n : ℝ) ^ γ
        = ((n : ℝ) / (4 * (2 : ℝ) ^ α)) ^ γ := by
          rw [Real.div_rpow (Nat.cast_nonneg n) (by positivity), Real.rpow_neg (by positivity),
            inv_mul_eq_div]
      _ ≤ ((2 : ℝ) ^ (α * (m : ℝ))) ^ γ := Real.rpow_le_rpow (by positivity) hlow hγ_pos.le
  have hexp_ge : (n : ℝ) ^ (2 - 1 / s - ε) ≤ (n : ℝ) ^ γ :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by simp only [γ]; linarith)
  have hcast : ((thinnedProductGraph SX SY).edgeCount : ℝ) ≤ (extremalNumber n H.toLayeredGraph.toSimpleGraph : ℝ) :=
    Nat.cast_le.mpr (hG_edges.trans hex_ge)
  nlinarith [hord.2.2.2.2, show (0 : ℝ) < (4 * (2 : ℝ) ^ α) ^ (-γ) by positivity]

end Layered
