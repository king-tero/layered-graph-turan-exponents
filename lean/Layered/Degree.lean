import Layered.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.SuccPred
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Quantitative maximum-degree Turán lower bounds (Section 4)

Self-contained formalization of Theorem `degree` (both the uniform `1/16` bound and the
asymptotic `(1 - ε)/8` bound) using only finite `Fintype` and `Finset` sums:
1. Scalar `log cosh` inequalities and fractional-moment gap (`BB2`–`BB4`, `G3`).
2. Randomly thinned Hamming host with empirical column-entropy lower bound (`G4`).
3. Fractional-moment partition function recursion, Gibbs/KL lower bound (`G5`), and
   balanced-layer upper bound (`G6`, `BB5`).
4. Short-cycle counting, parallel-edge and short-cycle switching, component-merging switches,
   and `theorem_degree`.
-/

namespace Layered

noncomputable section

open scoped BigOperators
open Finset

section DegreeAux

/-- Sign value in `{-1, 1}` for a Boolean. -/
private def degSign (b : Bool) : ℝ := if b then 1 else -1

private lemma degSign_neg (b : Bool) : degSign (!b) = -degSign b := by
  cases b <;> simp [degSign]

private lemma degSign_sq (b : Bool) : degSign b ^ 2 = 1 := by
  cases b <;> simp [degSign]

private lemma degSign_mul_ge_neg_one (a b : Bool) : -1 ≤ degSign a * degSign b := by
  cases a <;> cases b <;> norm_num [degSign]

/-- Sum of `{-1, 1}` signs over a finite index type. -/
private def degSignSum {n : ℕ} (σ : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, degSign (σ i)

private lemma degSignSum_neg {n : ℕ} (σ : Fin n → Bool) :
    degSignSum (fun i => !σ i) = -degSignSum σ := by
  simp [degSignSum, degSign_neg, Finset.sum_neg_distrib]

private lemma degSignSum_eq_two_mul_card_sub {n : ℕ} (σ : Fin n → Bool) :
    degSignSum σ = 2 * ((Finset.univ.filter fun i => σ i = true).card : ℝ) - (n : ℝ) := by
  have h1 : degSignSum σ = ∑ i : Fin n, ((if σ i = true then (2 : ℝ) else 0) - 1) := by
    apply Finset.sum_congr rfl; intro i _; cases σ i <;> norm_num [degSign]
  rw [h1, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  ring

private lemma abs_degSignSum_le {n : ℕ} (σ : Fin n → Bool) : |degSignSum σ| ≤ (n : ℝ) := by
  rw [degSignSum]
  calc
    |∑ i : Fin n, degSign (σ i)| ≤ ∑ i : Fin n, |degSign (σ i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin n, (1 : ℝ) := by
      apply Finset.sum_congr rfl; intro i _; cases σ i <;> simp [degSign]
    _ = (n : ℝ) := by simp

/-- Mean of a Boolean sign vector. -/
private def degMeanSign {n : ℕ} (σ : Fin n → Bool) : ℝ :=
  degSignSum σ / (n : ℝ)

private lemma degMeanSign_sq_le_one {n : ℕ} (σ : Fin n → Bool) : degMeanSign σ ^ 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [degMeanSign]
  · have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [degMeanSign, div_pow, div_le_one (sq_pos_of_pos hnr), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_degSignSum_le σ) 2

/-- Single-sign Bernoulli probability with mean `u ∈ [-1, 1]`. -/
private def degSignProb (u : ℝ) (b : Bool) : ℝ :=
  if b then (1 + u) / 2 else (1 - u) / 2

private lemma degSignProb_nonneg {u : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1) (b : Bool) :
    0 ≤ degSignProb u b := by
  cases b <;> dsimp [degSignProb] <;> linarith

private lemma degSignProb_sum (u : ℝ) : ∑ b : Bool, degSignProb u b = 1 := by
  simp [degSignProb]; ring

private lemma degSignProb_zero (b : Bool) : degSignProb 0 b = (2 : ℝ)⁻¹ := by
  cases b <;> norm_num [degSignProb]

private lemma degSignProb_neg (u : ℝ) (b : Bool) : degSignProb (-u) b = degSignProb u (!b) := by
  cases b <;> dsimp [degSignProb] <;> ring

private lemma hasDerivAt_degSignProb (u : ℝ) (b : Bool) :
    HasDerivAt (fun t => degSignProb t b) (degSign b / 2) u := by
  cases b
  · change HasDerivAt (fun t => (1 - t) / 2) ((-1 : ℝ) / 2) u
    have h := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).div_const (2 : ℝ)
    convert h using 1; norm_num
  · change HasDerivAt (fun t => (1 + t) / 2) ((1 : ℝ) / 2) u
    have h := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).div_const (2 : ℝ)
    convert h using 1; norm_num

private lemma prod_degSignProb_nonneg {ι : Type*} [Fintype ι] {u : ℝ}
    (hu0 : -1 ≤ u) (hu1 : u ≤ 1) (σ : ι → Bool) :
    0 ≤ ∏ i : ι, degSignProb u (σ i) :=
  Finset.prod_nonneg fun i _ => degSignProb_nonneg hu0 hu1 (σ i)

private lemma sum_prod_degSignProb {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ℝ) :
    ∑ σ : ι → Bool, ∏ i : ι, degSignProb u (σ i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => degSignProb u b)]
  simp only [degSignProb_sum, Finset.prod_const_one]

private lemma prod_degSignProb_eq_pow {n : ℕ} (u : ℝ) (σ : Fin n → Bool) :
    ∏ i : Fin n, degSignProb u (σ i) =
      ((1 + u) / 2) ^ (Finset.univ.filter fun i => σ i = true).card *
      ((1 - u) / 2) ^ (Finset.univ.filter fun i => σ i = false).card := by
  have hdisj : Disjoint (Finset.univ.filter fun i => σ i = true)
      (Finset.univ.filter fun i => σ i = false) := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
  have hunion : (Finset.univ.filter fun i => σ i = true) ∪
      (Finset.univ.filter fun i => σ i = false) = Finset.univ := by
    ext i; simp
  conv_lhs => rw [← hunion, Finset.prod_union hdisj]
  congr 1
  · calc
      ∏ i ∈ Finset.univ.filter (fun i => σ i = true), degSignProb u (σ i) =
          ∏ _i ∈ Finset.univ.filter (fun i => σ i = true), ((1 + u) / 2) :=
        Finset.prod_congr rfl fun i hi => by simp [degSignProb, (Finset.mem_filter.mp hi).2]
      _ = _ := Finset.prod_const _
  · calc
      ∏ i ∈ Finset.univ.filter (fun i => σ i = false), degSignProb u (σ i) =
          ∏ _i ∈ Finset.univ.filter (fun i => σ i = false), ((1 - u) / 2) :=
        Finset.prod_congr rfl fun i hi => by simp [degSignProb, (Finset.mem_filter.mp hi).2]
      _ = _ := Finset.prod_const _

/-- Splitting `Fin (n + 1) → Bool` at coordinate `i`. -/
private def insertNthBoolEquiv {n : ℕ} (i : Fin (n + 1)) :
    Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun p := i.insertNth p.1 p.2
  invFun σ := (σ i, i.removeNth σ)
  left_inv := fun ⟨b, τ⟩ => by ext <;> simp
  right_inv σ := Fin.insertNth_self_removeNth i σ

/-- Binomial mode lower bound: at `p = k / M`, the `k`-th binomial term is at least `1 / (M + 1)`. -/
private lemma binom_mode_ge (M k : ℕ) (hk : k ≤ M) :
    (1 : ℝ) / ((M : ℝ) + 1) ≤
      (M.choose k : ℝ) * ((k : ℝ) / (M : ℝ)) ^ k * (((M - k : ℕ) : ℝ) / (M : ℝ)) ^ (M - k) := by
  have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    norm_num
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [div_le_iff₀ hM1]; simp [div_self hMr.ne']
  rcases eq_or_lt_of_le hk with rfl | hklt
  · rw [div_le_iff₀ hM1]; simp [div_self hMr.ne']
  let p : ℝ := (k : ℝ) / (M : ℝ)
  let q : ℝ := ((M - k : ℕ) : ℝ) / (M : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  let term : ℕ → ℝ := fun j => (M.choose j : ℝ) * p ^ j * q ^ (M - j)
  have hstep : ∀ j : ℕ, j < M →
      term (j + 1) - term j =
        (M.choose j : ℝ) * p ^ j * q ^ (M - (j + 1)) *
          ((M : ℝ) * ((k : ℝ) - (j : ℝ) - 1) + (k : ℝ)) / (((j : ℝ) + 1) * (M : ℝ)) := by
    intro j hj
    have hch : (M.choose (j + 1) : ℝ) * ((j : ℝ) + 1) =
        (M.choose j : ℝ) * ((M - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq M j
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hsub : M - j = M - (j + 1) + 1 := by omega
    have hch' : (M.choose (j + 1) : ℝ) =
        (M.choose j : ℝ) * ((M : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) := by
      rw [eq_div_iff hj1.ne', hch, Nat.cast_sub hj.le]
    have hqk : q = ((M : ℝ) - (k : ℝ)) / (M : ℝ) := by simp [q, Nat.cast_sub hk]
    dsimp [term]
    rw [hsub, pow_succ p j, pow_succ q (M - (j + 1)), hch', hqk]
    dsimp [p]
    field_simp [hj1.ne', hMr.ne']
    ring
  have hmax : ∀ j : ℕ, j ≤ M → term j ≤ term k := by
    have hinc : ∀ d j : ℕ, j + d = k → term j ≤ term k := by
      intro d; induction d with
      | zero => intro j hj; subst hj; exact le_rfl
      | succ d ih =>
        intro j hj
        have hs := hstep j (by omega)
        have hnum : (0 : ℝ) ≤ (M : ℝ) * ((k : ℝ) - (j : ℝ) - 1) + (k : ℝ) := by
          have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
          nlinarith
        have hdiff : 0 ≤ term (j + 1) - term j := by rw [hs]; positivity
        exact le_trans (by linarith) (ih (j + 1) (by omega))
    have hdec : ∀ d : ℕ, k + d ≤ M → term (k + d) ≤ term k := by
      intro d; induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have hs := hstep (k + d) (by omega)
        have hnum : (M : ℝ) * ((k : ℝ) - ((k + d : ℕ) : ℝ) - 1) + (k : ℝ) ≤ 0 := by
          push_cast; nlinarith [show (k : ℝ) ≤ (M : ℝ) by exact_mod_cast hk]
        have hdiff : term (k + d + 1) - term (k + d) ≤ 0 := by
          rw [hs]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum) (by positivity)
        rw [show k + (d + 1) = k + d + 1 by omega]
        linarith [ih (by omega)]
    intro j hj
    rcases le_total j k with hjk | hkj
    · exact hinc (k - j) j (Nat.add_sub_of_le hjk)
    · simpa [Nat.add_sub_of_le hkj] using hdec (j - k) (by omega)
  have hpq : p + q = 1 := by
    dsimp [p, q]; rw [← add_div, ← Nat.cast_add, Nat.add_sub_of_le hk, div_self hMr.ne']
  have hsum : ∑ j ∈ Finset.range (M + 1), term j = 1 := by
    have h := add_pow p q M
    rw [hpq, one_pow] at h
    rw [h]
    apply Finset.sum_congr rfl; intro j _; dsimp [term]; ring
  have hle : (1 : ℝ) ≤ ((M : ℝ) + 1) * term k := by
    calc
      (1 : ℝ) = ∑ j ∈ Finset.range (M + 1), term j := hsum.symm
      _ ≤ ∑ _j ∈ Finset.range (M + 1), term k :=
        Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((M : ℝ) + 1) * term k := by simp [Nat.cast_add]
  exact (div_le_iff₀' hM1).mpr hle

/-- Subadditivity of `x ↦ x ^ θ` for `0 < θ ≤ 1`. -/
private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {a : ι → ℝ} {θ : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (∑ i ∈ s, a i) ^ θ ≤ ∑ i ∈ s, a i ^ θ := by
  have hS0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  rcases eq_or_lt_of_le hS0 with hSz | hSp
  · rw [← hSz, Real.zero_rpow hθ0.ne']
    exact Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) θ
  · have h1 : (1 : ℝ) ≤ ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ θ := by
      calc
        (1 : ℝ) = ∑ i ∈ s, a i / ∑ j ∈ s, a j := by
          rw [← Finset.sum_div, div_self hSp.ne']
        _ ≤ ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ θ := Finset.sum_le_sum fun i hi => by
          simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (ha i hi) hS0)
            ((div_le_one hSp).mpr (Finset.single_le_sum ha hi)) hθ0.le hθ1
    have hSpθ : 0 < (∑ j ∈ s, a j) ^ θ := Real.rpow_pos_of_pos hSp θ
    calc
      (∑ i ∈ s, a i) ^ θ = (∑ i ∈ s, a i) ^ θ * 1 := (mul_one _).symm
      _ ≤ (∑ i ∈ s, a i) ^ θ * ∑ i ∈ s, (a i / ∑ j ∈ s, a j) ^ θ :=
        mul_le_mul_of_nonneg_left h1 hSpθ.le
      _ = ∑ i ∈ s, a i ^ θ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
        rw [Real.div_rpow (ha i hi) hS0, mul_div_cancel₀ _ hSpθ.ne']

/-- Exponential eventually dominates any constant times `(m + 1) ^ K`. -/
private lemma exists_const_pow_lt_exp (C : ℝ) (K : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → C * ((m : ℝ) + 1) ^ K < Real.exp (c * (m : ℝ)) := by
  let B : ℝ := max C 0 * (2 : ℝ) ^ K * ((K + 1).factorial : ℝ) / c ^ (K + 1)
  refine ⟨Nat.ceil B + 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := by omega
  have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hBm : B < (m : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hexp : (c * (m : ℝ)) ^ (K + 1) / ((K + 1).factorial : ℝ) ≤ Real.exp (c * (m : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (m : ℝ)) (mul_nonneg hc.le hmr.le) (K + 1)
  have hfac : (0 : ℝ) < ((K + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hcK : (0 : ℝ) < c ^ (K + 1) := pow_pos hc _
  have hm1le : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hpow : ((m : ℝ) + 1) ^ K ≤ (2 : ℝ) ^ K * (m : ℝ) ^ K := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hm1le K
  have hBmul : max C 0 * (2 : ℝ) ^ K * ((K + 1).factorial : ℝ) < c ^ (K + 1) * (m : ℝ) :=
    ((div_lt_iff₀ hcK).mp hBm).trans_eq (mul_comm _ _)
  have hmKp : (0 : ℝ) < (m : ℝ) ^ K := pow_pos hmr K
  have hC1 : max C 0 * (2 : ℝ) ^ K * (m : ℝ) ^ K <
      (c * (m : ℝ)) ^ (K + 1) / ((K + 1).factorial : ℝ) := by
    rw [lt_div_iff₀ hfac, mul_pow, pow_succ (m : ℝ) K]; nlinarith
  calc
    C * ((m : ℝ) + 1) ^ K ≤ max C 0 * ((m : ℝ) + 1) ^ K :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ((2 : ℝ) ^ K * (m : ℝ) ^ K) :=
      mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    _ = max C 0 * (2 : ℝ) ^ K * (m : ℝ) ^ K := by ring
    _ < (c * (m : ℝ)) ^ (K + 1) / ((K + 1).factorial : ℝ) := hC1
    _ ≤ Real.exp (c * (m : ℝ)) := hexp

/-- Summation by parts with nonnegative geometric weights `θ ^ i` (`0 ≤ θ ≤ 1`). -/
private lemma sum_by_parts_geom_le {d : ℕ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (b c : Fin (d + 1) → ℝ)
    (hpref : ∀ t : Fin (d + 1),
      ∑ j : Fin (t.val + 1), b ⟨j.val, by omega⟩ ≤ ∑ j : Fin (t.val + 1), c ⟨j.val, by omega⟩) :
    ∑ i : Fin (d + 1), θ ^ i.val * b i ≤ ∑ i : Fin (d + 1), θ ^ i.val * c i := by
  have hid : ∀ (n : ℕ) (x : Fin (n + 1) → ℝ),
      ∑ i : Fin (n + 1), θ ^ i.val * x i =
        θ ^ n * (∑ j : Fin (n + 1), x j) +
          ∑ t : Fin n, (θ ^ t.val - θ ^ (t.val + 1)) *
            (∑ j : Fin (t.val + 1), x ⟨j.val, by omega⟩) := by
    intro n; induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Fin.sum_univ_castSucc (n := k + 1) (f := fun i => θ ^ i.val * x i)]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (fun i => x i.castSucc)]
      rw [Fin.sum_univ_castSucc (n := k + 1) (f := x)]
      rw [Fin.sum_univ_castSucc (n := k) (f := fun t : Fin (k + 1) =>
        (θ ^ t.val - θ ^ (t.val + 1)) * ∑ j : Fin (t.val + 1), x ⟨j.val, by omega⟩)]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hlast : ∑ j : Fin (k + 1), x ⟨j.val, by omega⟩ = ∑ j : Fin (k + 1), x j.castSucc := rfl
      have hmid : ∑ t : Fin k, (θ ^ t.val - θ ^ (t.val + 1)) *
            ∑ j : Fin (t.val + 1), x (⟨j.val, by omega⟩ : Fin (k + 1)).castSucc =
          ∑ t : Fin k, (θ ^ t.val - θ ^ (t.val + 1)) *
            ∑ j : Fin (t.val + 1), x ⟨j.val, by omega⟩ := rfl
      rw [hlast, hmid]; ring
  let x : Fin (d + 1) → ℝ := fun i => b i - c i
  have hS : ∀ t : Fin (d + 1), ∑ j : Fin (t.val + 1), x ⟨j.val, by omega⟩ ≤ 0 := fun t => by
    dsimp [x]; rw [Finset.sum_sub_distrib]; linarith [hpref t]
  have hnonpos : ∑ i : Fin (d + 1), θ ^ i.val * x i ≤ 0 := by
    rw [hid d x]
    apply add_nonpos
    · exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hθ0 _) (hS (Fin.last d))
    · apply Finset.sum_nonpos; intro t _
      exact mul_nonpos_of_nonneg_of_nonpos
        (by rw [pow_succ]; nlinarith [pow_nonneg hθ0 t.val]) (hS t.castSucc)
  have hsub : ∑ i : Fin (d + 1), θ ^ i.val * x i =
      ∑ i : Fin (d + 1), θ ^ i.val * b i - ∑ i : Fin (d + 1), θ ^ i.val * c i := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; dsimp [x]; ring
  linarith

/-- Elementary bound `exp (y / 2) ≤ 1 + y` for `y ∈ [0, 1]`. -/
private lemma exp_half_le_one_add {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp (y / 2) ≤ 1 + y := by
  have h1 := Real.exp_bound (x := y / 2) (by rw [abs_of_nonneg (by linarith)]; linarith) (n := 2)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    pow_zero, div_one, zero_add, pow_one, Nat.cast_ofNat] at h1
  rw [abs_le, abs_of_nonneg (by linarith)] at h1
  nlinarith

/-- MVT helper: if `g' ≥ 0` on `[a, b]` then `g a ≤ g b`. -/
private lemma le_of_hasDerivAt_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hnn : ∀ t ∈ Set.Icc a b, 0 ≤ g' t) : g a ≤ g b := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact hnn t (interior_subset ht))
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- MVT helper: if `g' ≤ 0` on `[a, b]` then `g b ≤ g a`. -/
private lemma ge_of_hasDerivAt_Icc {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hnp : ∀ t ∈ Set.Icc a b, g' t ≤ 0) : g b ≤ g a := by
  have := le_of_hasDerivAt_Icc hab (fun t ht => (hd t ht).fun_neg)
    (fun t ht => neg_nonneg.mpr (hnp t ht))
  linarith

/-- MVT helper: if `g 0 ≥ 0` and `g' t ≥ 0` for `t ≥ 0` then `g s ≥ 0` for `s ≥ 0`. -/
private lemma nonneg_of_hasDerivAt_Ici {g g' : ℝ → ℝ} (h0 : 0 ≤ g 0)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivAt g (g' t) t)
    (hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ g s :=
  h0.trans (le_of_hasDerivAt_Icc hs (fun t ht => hd t ht.1) (fun t ht => hnn t ht.1))

private lemma hasDerivAt_comp_fn (g : ℝ → ℝ) {f : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f (g t)) (f' * g') x :=
  hf.comp x hg

private lemma hasDerivAt_shift_add {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (hf : HasDerivAt f f' (x + c)) : HasDerivAt (fun t => f (t + c)) f' x := by
  have h := hasDerivAt_comp_fn (fun t => t + c) hf ((hasDerivAt_id' x).fun_add (hasDerivAt_const x c))
  simpa using h

private lemma hasDerivAt_shift_sub {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (hf : HasDerivAt f f' (x - c)) : HasDerivAt (fun t => f (t - c)) f' x := by
  have h := hasDerivAt_comp_fn (fun t => t - c) hf ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x c))
  simpa using h

private lemma hasDerivAt_add_shift {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (hf : HasDerivAt f f' (c + x)) : HasDerivAt (fun t => f (c + t)) f' x := by
  have h := hasDerivAt_comp_fn (fun t => c + t) hf ((hasDerivAt_const x c).fun_add (hasDerivAt_id' x))
  simpa using h

private lemma hasDerivAt_sub_shift {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ)
    (hf : HasDerivAt f f' (c - x)) : HasDerivAt (fun t => f (c - t)) (-f') x := by
  have h := hasDerivAt_comp_fn (fun t => c - t) hf ((hasDerivAt_const x c).fun_sub (hasDerivAt_id' x))
  simpa using h

/-- Product-rule helper for finite products of `degSignProb (t * u) (σ i)`. -/
private lemma hasDerivAt_finset_prod_fn {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f f' : ι → ℝ → ℝ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i t) t) :
    HasDerivAt (fun y => ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j t) * f' i t) t := by
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hmul := hfa.fun_mul hfs
    have hfun : (fun y => ∏ i ∈ insert a s, f i y) =
        (fun y => f a y * ∏ i ∈ s, f i y) := by
      ext y; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a t), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i hi
    have hia : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia,
      Finset.prod_insert (by simp [Finset.mem_erase, ha])]
    ring

end DegreeAux

/-! ### Part 1: Scalar `log cosh` inequalities (§4.1) -/

section ScalarLogCosh

private def logCosh (t : ℝ) : ℝ := Real.log (Real.cosh t)

private def coshPow (θ t : ℝ) : ℝ := Real.cosh t ^ θ

private lemma logCosh_zero : logCosh 0 = 0 := by simp [logCosh]

private lemma logCosh_neg (t : ℝ) : logCosh (-t) = logCosh t := by simp [logCosh]

private lemma logCosh_nonneg (t : ℝ) : 0 ≤ logCosh t :=
  Real.log_nonneg (Real.one_le_cosh t)

private lemma coshPow_pos (θ t : ℝ) : 0 < coshPow θ t :=
  Real.rpow_pos_of_pos (Real.cosh_pos t) θ

private lemma coshPow_ge_one {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) : 1 ≤ coshPow θ t :=
  Real.one_le_rpow (Real.one_le_cosh t) hθ

private lemma coshPow_neg (θ t : ℝ) : coshPow θ (-t) = coshPow θ t := by simp [coshPow]

private lemma coshPow_eq_exp (θ t : ℝ) : coshPow θ t = Real.exp (θ * logCosh t) := by
  rw [coshPow, logCosh, Real.rpow_def_of_pos (Real.cosh_pos t), mul_comm]

private lemma one_sub_tanh_sq (t : ℝ) : 1 - Real.tanh t ^ 2 = (Real.cosh t ^ 2)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp [hc]
  linarith [Real.cosh_sq_sub_sinh_sq t]

private lemma tanh_sq_lt_one (t : ℝ) : Real.tanh t ^ 2 < 1 := by
  have h := one_sub_tanh_sq t
  have : 0 < (Real.cosh t ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos t))
  linarith

private lemma tanh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)

private lemma hasDerivAt_logCosh (t : ℝ) : HasDerivAt logCosh (Real.tanh t) t := by
  have h : HasDerivAt (fun y => Real.log (Real.cosh y)) (Real.sinh t / Real.cosh t) t :=
    (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'
  rwa [← Real.tanh_eq_sinh_div_cosh] at h

private lemma hasDerivAt_tanh' (t : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have h := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
  have hfn : (fun y => Real.sinh y / Real.cosh y) = Real.tanh :=
    funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm
  rw [hfn] at h
  convert h using 1
  rw [one_sub_tanh_sq]
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  field_simp [hc]
  linarith [Real.cosh_sq_sub_sinh_sq t]

private lemma hasDerivAt_coshPow (θ t : ℝ) :
    HasDerivAt (coshPow θ) (θ * Real.tanh t * coshPow θ t) t := by
  rw [show coshPow θ = fun s => Real.exp (θ * logCosh s) from funext (coshPow_eq_exp θ)]
  have h := ((hasDerivAt_logCosh t).const_mul θ).exp
  convert h using 1
  dsimp only; rw [mul_comm]

private lemma hasDerivAt_coshPow_deriv (θ t : ℝ) :
    HasDerivAt (fun s => θ * Real.tanh s * coshPow θ s)
      (θ * (1 - (1 - θ) * Real.tanh t ^ 2) * coshPow θ t) t := by
  have h := ((hasDerivAt_tanh' t).const_mul θ).fun_mul (hasDerivAt_coshPow θ t)
  convert h using 1; ring

private lemma monotone_coshPow_deriv {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    Monotone (fun s => θ * Real.tanh s * coshPow θ s) := by
  intro a b hab
  apply le_of_hasDerivAt_Icc hab (fun t _ => hasDerivAt_coshPow_deriv θ t)
  intro t _
  have h1 : 0 ≤ 1 - (1 - θ) * Real.tanh t ^ 2 := by
    have := tanh_sq_lt_one t; have hθ' : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    nlinarith [sq_nonneg (Real.tanh t)]
  exact mul_nonneg (mul_nonneg hθ0 h1) (coshPow_pos θ t).le

private lemma tanh_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.tanh t ≤ t := by
  have h := nonneg_of_hasDerivAt_Ici (g := fun s => s - Real.tanh s)
    (g' := fun s => Real.tanh s ^ 2) (by simp)
    (fun s _ => by
      convert (hasDerivAt_id' s).fun_sub (hasDerivAt_tanh' s) using 1; ring)
    (fun s _ => sq_nonneg _) ht
  linarith

private lemma tanh_sq_le_sq (t : ℝ) : Real.tanh t ^ 2 ≤ t ^ 2 := by
  rcases le_total 0 t with ht | ht
  · have h1 := tanh_le_self_of_nonneg ht
    have h0 : 0 ≤ Real.tanh t := by
      rcases eq_or_lt_of_le ht with rfl | htp
      · simp
      · exact (tanh_pos_of_pos htp).le
    nlinarith
  · have h1 := tanh_le_self_of_nonneg (neg_nonneg.mpr ht)
    rw [Real.tanh_neg] at h1
    have h0 : Real.tanh t ≤ 0 := by
      rcases eq_or_lt_of_le ht with rfl | htn
      · simp
      · have := tanh_pos_of_pos (neg_pos.mpr htn); rw [Real.tanh_neg] at this; linarith
    nlinarith

private lemma logCosh_le_half_sq (t : ℝ) : logCosh t ≤ t ^ 2 / 2 := by
  suffices ∀ s : ℝ, 0 ≤ s → logCosh s ≤ s ^ 2 / 2 by
    rcases le_total 0 t with ht | ht
    · exact this t ht
    · simpa [logCosh_neg, neg_sq] using this (-t) (neg_nonneg.mpr ht)
  intro s hs
  have h := nonneg_of_hasDerivAt_Ici (g := fun x => x ^ 2 / 2 - logCosh x)
    (g' := fun x => x - Real.tanh x) (by simp [logCosh_zero])
    (fun x _ => by
      convert ((hasDerivAt_pow 2 x).div_const 2).fun_sub (hasDerivAt_logCosh x) using 1; ring)
    (fun x hx => by linarith [tanh_le_self_of_nonneg hx]) hs
  linarith

private lemma logCosh_ge_taylor (t : ℝ) : t ^ 2 / 2 - t ^ 4 / 12 ≤ logCosh t := by
  suffices ∀ s : ℝ, 0 ≤ s → s ^ 2 / 2 - s ^ 4 / 12 ≤ logCosh s by
    rcases le_total 0 t with ht | ht
    · exact this t ht
    · have := this (-t) (neg_nonneg.mpr ht)
      rw [logCosh_neg] at this; linarith
  intro s hs
  have hg1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.tanh x - x + x ^ 3 / 3 := fun x hx =>
    nonneg_of_hasDerivAt_Ici (g := fun y => Real.tanh y - y + y ^ 3 / 3)
      (g' := fun y => y ^ 2 - Real.tanh y ^ 2) (by norm_num)
      (fun y _ => by
        convert ((hasDerivAt_tanh' y).fun_sub (hasDerivAt_id' y)).fun_add
          ((hasDerivAt_pow 3 y).div_const 3) using 1; ring)
      (fun y _ => by linarith [tanh_sq_le_sq y]) hx
  have hg2 := nonneg_of_hasDerivAt_Ici (g := fun x => logCosh x - x ^ 2 / 2 + x ^ 4 / 12)
    (g' := fun x => Real.tanh x - x + x ^ 3 / 3) (by simp [logCosh_zero])
    (fun x _ => by
      convert ((hasDerivAt_logCosh x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).fun_add
        ((hasDerivAt_pow 4 x).div_const 12) using 1; ring)
    hg1 hs
  linarith

private lemma mul_tanh_sub_logCosh_le {y : ℝ} (hy : 0 ≤ y) :
    y * Real.tanh y - logCosh y ≤ y ^ 2 / 2 := by
  have h := nonneg_of_hasDerivAt_Ici (g := fun t => t ^ 2 / 2 - (t * Real.tanh t - logCosh t))
    (g' := fun t => t * Real.tanh t ^ 2) (by simp [logCosh_zero])
    (fun t _ => by
      convert ((hasDerivAt_pow 2 t).div_const 2).fun_sub
        (((hasDerivAt_id' t).fun_mul (hasDerivAt_tanh' t)).fun_sub (hasDerivAt_logCosh t)) using 1
      ring)
    (fun t ht => by positivity) hy
  linarith

private lemma logCosh_div_antitone {h α β : ℝ} (hh : 0 ≤ h) (hα : 0 < α) (hαβ : α ≤ β) :
    logCosh (β * h) / β - h ^ 2 / 2 * β ≤ logCosh (α * h) / α - h ^ 2 / 2 * α := by
  apply ge_of_hasDerivAt_Icc hαβ
    (g' := fun x => (x * h * Real.tanh (x * h) - logCosh (x * h)) / x ^ 2 - h ^ 2 / 2)
  · intro x hx
    have hxp : 0 < x := lt_of_lt_of_le hα hx.1
    have h1 : HasDerivAt (fun t => logCosh (t * h)) (Real.tanh (x * h) * (1 * h)) x :=
      hasDerivAt_comp_fn (fun t => t * h) (hasDerivAt_logCosh (x * h)) ((hasDerivAt_id' x).mul_const h)
    convert (h1.fun_div (hasDerivAt_id' x) hxp.ne').fun_sub
      ((hasDerivAt_id' x).const_mul (h ^ 2 / 2)) using 1
    ring
  · intro x hx
    have hxp : 0 < x := lt_of_lt_of_le hα hx.1
    rw [sub_nonpos, div_le_iff₀ (sq_pos_of_pos hxp)]
    have hxb := mul_tanh_sub_logCosh_le (mul_nonneg hxp.le hh)
    nlinarith

/-- First-difference bound on `G'` without integration. -/
private lemma coshPow_deriv_half_diff_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    (θ * Real.tanh (x + q) * coshPow θ (x + q) -
      θ * Real.tanh (x - q) * coshPow θ (x - q)) / 2 ≤
      θ * q * (coshPow θ (x + q) + coshPow θ (x - q)) / 2 := by
  let G' : ℝ → ℝ := fun t => θ * Real.tanh t * coshPow θ t
  let G'' : ℝ → ℝ := fun t => θ * (1 - (1 - θ) * Real.tanh t ^ 2) * coshPow θ t
  have h := nonneg_of_hasDerivAt_Ici
    (g := fun s => θ * s * (coshPow θ (x + s) + coshPow θ (x - s)) - (G' (x + s) - G' (x - s)))
    (g' := fun s => (θ * coshPow θ (x + s) - G'' (x + s)) +
      (θ * coshPow θ (x - s) - G'' (x - s)) + θ * s * (G' (x + s) - G' (x - s)))
    (by norm_num)
    (fun s _ => by
      have hp := hasDerivAt_add_shift x (hasDerivAt_coshPow θ (x + s))
      have hm := hasDerivAt_sub_shift x (hasDerivAt_coshPow θ (x - s))
      have hp' := hasDerivAt_add_shift x (hasDerivAt_coshPow_deriv θ (x + s))
      have hm' := hasDerivAt_sub_shift x (hasDerivAt_coshPow_deriv θ (x - s))
      convert (((hasDerivAt_id' s).const_mul θ).fun_mul (hp.fun_add hm)).fun_sub
        (hp'.fun_sub hm') using 1
      dsimp [G', G'']; ring)
    (fun s hs => by
      have hb : ∀ t, 0 ≤ θ * coshPow θ t - G'' t := fun t => by
        have : θ * coshPow θ t - G'' t = θ * (1 - θ) * Real.tanh t ^ 2 * coshPow θ t := by
          dsimp [G'']; ring
        rw [this]
        exact mul_nonneg (mul_nonneg (mul_nonneg hθ0 (by linarith)) (sq_nonneg _))
          (coshPow_pos θ t).le
      have hgm : 0 ≤ G' (x + s) - G' (x - s) :=
        sub_nonneg.mpr (monotone_coshPow_deriv hθ0 hθ1 (by linarith))
      exact add_nonneg (add_nonneg (hb _) (hb _)) (mul_nonneg (mul_nonneg hθ0 hs) hgm)) hq
  dsimp [G'] at h; linarith

/-- Second-difference bound on `G` without integration. -/
private lemma coshPow_second_diff_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    coshPow θ (x + 2 * q) - 2 * coshPow θ x + coshPow θ (x - 2 * q) ≤
      θ * q ^ 2 * (coshPow θ (x + 2 * q) + 2 * coshPow θ x + coshPow θ (x - 2 * q)) := by
  let H : ℝ → ℝ := fun s => coshPow θ (x + s) + coshPow θ (x - s)
  let H' : ℝ → ℝ := fun s =>
    θ * Real.tanh (x + s) * coshPow θ (x + s) - θ * Real.tanh (x - s) * coshPow θ (x - s)
  let H'' : ℝ → ℝ := fun s =>
    θ * (1 - (1 - θ) * Real.tanh (x + s) ^ 2) * coshPow θ (x + s) +
      θ * (1 - (1 - θ) * Real.tanh (x - s) ^ 2) * coshPow θ (x - s)
  have hH : ∀ s, HasDerivAt H (H' s) s := fun s => by
    have hp := hasDerivAt_add_shift x (hasDerivAt_coshPow θ (x + s))
    have hm := hasDerivAt_sub_shift x (hasDerivAt_coshPow θ (x - s))
    convert hp.fun_add hm using 1
  have hH' : ∀ s, HasDerivAt H' (H'' s) s := fun s => by
    have hp := hasDerivAt_add_shift x (hasDerivAt_coshPow_deriv θ (x + s))
    have hm := hasDerivAt_sub_shift x (hasDerivAt_coshPow_deriv θ (x - s))
    convert hp.fun_sub hm using 1; dsimp [H'']; ring
  have hH''_nn : ∀ s, 0 ≤ H'' s := fun s => by
    have hg : ∀ t, 0 ≤ θ * (1 - (1 - θ) * Real.tanh t ^ 2) * coshPow θ t := fun t =>
      mul_nonneg (mul_nonneg hθ0 (by have := tanh_sq_lt_one t; nlinarith [sq_nonneg (Real.tanh t)]))
        (coshPow_pos θ t).le
    exact add_nonneg (hg _) (hg _)
  have hH''_le : ∀ s, H'' s ≤ θ * H s := fun s => by
    have hg : ∀ t, θ * (1 - (1 - θ) * Real.tanh t ^ 2) * coshPow θ t ≤ θ * coshPow θ t :=
      fun t => by
        have : θ * coshPow θ t - θ * (1 - (1 - θ) * Real.tanh t ^ 2) * coshPow θ t =
            θ * (1 - θ) * Real.tanh t ^ 2 * coshPow θ t := by ring
        have hnn : 0 ≤ θ * (1 - θ) * Real.tanh t ^ 2 * coshPow θ t :=
          mul_nonneg (mul_nonneg (mul_nonneg hθ0 (by linarith)) (sq_nonneg _))
            (coshPow_pos θ t).le
        linarith
    dsimp [H, H'']; linarith [hg (x + s), hg (x - s)]
  have hH'_nn : ∀ s, 0 ≤ s → 0 ≤ H' s := fun s hs =>
    nonneg_of_hasDerivAt_Ici (by dsimp [H']; norm_num) (fun t _ => hH' t) (fun t _ => hH''_nn t) hs
  have hsec : ∀ s, 0 ≤ s → H s ≤ H 0 + s * H' s := fun s hs => by
    have h := nonneg_of_hasDerivAt_Ici (g := fun t => t * H' t - (H t - H 0))
      (g' := fun t => t * H'' t) (by norm_num)
      (fun t _ => by
        convert ((hasDerivAt_id' t).fun_mul (hH' t)).fun_sub
          ((hH t).fun_sub (hasDerivAt_const t (H 0))) using 1; ring)
      (fun t ht => mul_nonneg ht (hH''_nn t)) hs
    linarith
  have hη : ∀ s, 0 ≤ s → H' s ≤ θ * s / 2 * (H s + H 0) := fun s hs => by
    have h := nonneg_of_hasDerivAt_Ici (g := fun t => θ * t / 2 * (H t + H 0) - H' t)
      (g' := fun t => θ / 2 * (H t + H 0 + t * H' t) - H'' t) (by dsimp [H']; norm_num)
      (fun t _ => by
        convert ((((hasDerivAt_id' t).const_mul θ).div_const 2).fun_mul
          ((hH t).fun_add (hasDerivAt_const t (H 0)))).fun_sub (hH' t) using 1; ring)
      (fun t ht => by
        have h1 := hsec t ht; have h2 := hH''_le t; nlinarith) hs
    linarith
  have hχ := nonneg_of_hasDerivAt_Ici
    (g := fun t => θ * t ^ 2 / 4 * (H t + H 0) - (H t - H 0))
    (g' := fun t => (θ * t / 2 * (H t + H 0) - H' t) + θ * t ^ 2 / 4 * H' t) (by norm_num)
    (fun t _ => by
      convert ((((hasDerivAt_pow 2 t).const_mul θ).div_const 4).fun_mul
        ((hH t).fun_add (hasDerivAt_const t (H 0)))).fun_sub
        ((hH t).fun_sub (hasDerivAt_const t (H 0))) using 1; ring)
    (fun t ht => add_nonneg (sub_nonneg.mpr (hη t ht))
      (mul_nonneg (div_nonneg (mul_nonneg hθ0 (sq_nonneg t)) (by norm_num)) (hH'_nn t ht)))
    (show (0 : ℝ) ≤ 2 * q by linarith)
  have hH0 : H 0 = 2 * coshPow θ x := by dsimp [H]; ring_nf
  rw [hH0] at hχ; dsimp [H] at hχ; linarith

/-- Second-difference lower bound on `logCosh` without integration. -/
private lemma logCosh_second_diff_ge (x q : ℝ) (hq : 0 ≤ q) :
    q ^ 2 * (1 - x ^ 2 - 2 / 3 * q ^ 2) ≤
      (logCosh (x + 2 * q) - 2 * logCosh x + logCosh (x - 2 * q)) / 4 := by
  let H : ℝ → ℝ := fun s => logCosh (x + s) + logCosh (x - s)
  let H' : ℝ → ℝ := fun s => Real.tanh (x + s) - Real.tanh (x - s)
  let H'' : ℝ → ℝ := fun s => (1 - Real.tanh (x + s) ^ 2) + (1 - Real.tanh (x - s) ^ 2)
  have hH : ∀ s, HasDerivAt H (H' s) s := fun s => by
    convert (hasDerivAt_add_shift x (hasDerivAt_logCosh (x + s))).fun_add
      (hasDerivAt_sub_shift x (hasDerivAt_logCosh (x - s))) using 1
  have hH' : ∀ s, HasDerivAt H' (H'' s) s := fun s => by
    convert (hasDerivAt_add_shift x (hasDerivAt_tanh' (x + s))).fun_sub
      (hasDerivAt_sub_shift x (hasDerivAt_tanh' (x - s))) using 1
    dsimp [H'']; ring
  have hH'lb : ∀ s, 0 ≤ s → 0 ≤ H' s - (2 * (1 - x ^ 2) * s - 2 / 3 * s ^ 3) := fun s hs =>
    nonneg_of_hasDerivAt_Ici (g := fun t => H' t - (2 * (1 - x ^ 2) * t - 2 / 3 * t ^ 3))
      (g' := fun t => H'' t - (2 * (1 - x ^ 2) - 2 * t ^ 2)) (by dsimp [H']; norm_num)
      (fun t _ => by
        convert (hH' t).fun_sub (((hasDerivAt_id' t).const_mul (2 * (1 - x ^ 2))).fun_sub
          ((hasDerivAt_pow 3 t).const_mul (2 / 3))) using 1; ring)
      (fun t _ => by
        dsimp [H'']; nlinarith [tanh_sq_le_sq (x + t), tanh_sq_le_sq (x - t)]) hs
  have hres := nonneg_of_hasDerivAt_Ici
    (g := fun t => H t - H 0 - ((1 - x ^ 2) * t ^ 2 - 1 / 6 * t ^ 4))
    (g' := fun t => H' t - (2 * (1 - x ^ 2) * t - 2 / 3 * t ^ 3)) (by norm_num)
    (fun t _ => by
      convert ((hH t).fun_sub (hasDerivAt_const t (H 0))).fun_sub
        (((hasDerivAt_pow 2 t).const_mul (1 - x ^ 2)).fun_sub
          ((hasDerivAt_pow 4 t).const_mul (1 / 6))) using 1; ring)
    hH'lb (show (0 : ℝ) ≤ 2 * q by linarith)
  have hH0 : H 0 = 2 * logCosh x := by dsimp [H]; ring_nf
  rw [hH0] at hres; dsimp [H] at hres; linarith

/-- Expectation over `n` i.i.d. signs of mean `u`. -/
private def signExpect (n : ℕ) (q u : ℝ) (K : ℝ → ℝ) : ℝ :=
  ∑ σ : Fin n → Bool, (∏ i : Fin n, degSignProb u (σ i)) * K (q * degSignSum σ)

private lemma signExpect_mono {n : ℕ} {q u : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1)
    {K₁ K₂ : ℝ → ℝ} (hK : ∀ x, K₁ x ≤ K₂ x) :
    signExpect n q u K₁ ≤ signExpect n q u K₂ :=
  Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hK _) (prod_degSignProb_nonneg hu0 hu1 σ)

private lemma signExpect_pos {n : ℕ} {q u : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1)
    {K : ℝ → ℝ} (hK : ∀ x, 0 < K x) : 0 < signExpect n q u K := by
  by_contra hle
  push Not at hle
  have h0 : 0 ≤ signExpect n q u K :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (prod_degSignProb_nonneg hu0 hu1 σ) (hK _).le
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ =>
    mul_nonneg (prod_degSignProb_nonneg hu0 hu1 σ) (hK _).le).mp (le_antisymm hle h0)
  have hall : ∀ σ : Fin n → Bool, ∏ i : Fin n, degSignProb u (σ i) = 0 := fun σ =>
    (mul_eq_zero.mp (hz σ (Finset.mem_univ σ))).resolve_right (hK _).ne'
  have := sum_prod_degSignProb (ι := Fin n) u
  simp [hall] at this

private lemma signExpect_neg_u {n : ℕ} (q u : ℝ) (K : ℝ → ℝ) :
    signExpect n q (-u) K = signExpect n q u (fun x => K (-x)) := by
  dsimp [signExpect]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun σ i => !σ i
      invFun := fun σ i => !σ i
      left_inv := fun σ => by ext i; simp
      right_inv := fun σ => by ext i; simp }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro σ _
  simp [e, degSignProb_neg, degSignSum_neg, mul_neg]

private lemma signExpect_zero_odd {n : ℕ} (q : ℝ) {K : ℝ → ℝ} (hodd : ∀ x, K (-x) = -K x) :
    signExpect n q 0 K = 0 := by
  have h := signExpect_neg_u (n := n) q 0 K
  simp only [neg_zero, hodd] at h
  have h2 : signExpect n q 0 (fun x => -K x) = -signExpect n q 0 K := by
    simp [signExpect, Finset.sum_neg_distrib]
  linarith

private lemma signExpect_nonneg_of_odd_mono {n : ℕ} {q u b : ℝ}
    (hq : 0 ≤ q) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hb : 0 ≤ b)
    {Ψ : ℝ → ℝ} (hodd : ∀ y, Ψ (-y) = -Ψ y) (hmono : Monotone Ψ) :
    0 ≤ signExpect n q u (fun x => Ψ (x + b)) := by
  have hΨ0 : Ψ 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith
  have hge : ∀ τ : Fin n → Bool, 0 ≤ degSignSum τ →
      0 ≤ (∏ i : Fin n, degSignProb u (τ i)) * Ψ (q * degSignSum τ + b) +
        (∏ i : Fin n, degSignProb u (!τ i)) * Ψ (-(q * degSignSum τ) + b) := by
    intro τ hτ
    set nt := (Finset.univ.filter fun i => τ i = true).card
    set nf := (Finset.univ.filter fun i => τ i = false).card
    have hntf : nf ≤ nt := by
      have htot : nt + nf = n := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (p := fun i => τ i = true)
        simpa [nt, nf, Bool.not_eq_true] using this
      have hs := degSignSum_eq_two_mul_card_sub τ
      have h1 : (n : ℝ) ≤ 2 * (nt : ℝ) := by dsimp [nt]; linarith
      have h2 : n ≤ 2 * nt := by exact_mod_cast h1
      omega
    have hp1 : ∏ i : Fin n, degSignProb u (τ i) = ((1 + u) / 2) ^ nt * ((1 - u) / 2) ^ nf :=
      prod_degSignProb_eq_pow u τ
    have hp2 : ∏ i : Fin n, degSignProb u (!τ i) = ((1 + u) / 2) ^ nf * ((1 - u) / 2) ^ nt := by
      rw [prod_degSignProb_eq_pow (σ := fun i => !τ i)]
      congr 2 <;> (apply congrArg Finset.card; ext i; cases τ i <;> simp)
    have hp_le : ∏ i : Fin n, degSignProb u (!τ i) ≤ ∏ i : Fin n, degSignProb u (τ i) := by
      rw [hp1, hp2]
      have hsub : nt = nf + (nt - nf) := (Nat.add_sub_of_le hntf).symm
      conv_lhs => rw [hsub, pow_add]
      conv_rhs => rw [hsub, pow_add]
      have hpow : ((1 - u) / 2) ^ (nt - nf) ≤ ((1 + u) / 2) ^ (nt - nf) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
      have hcomm : 0 ≤ ((1 + u) / 2) ^ nf * ((1 - u) / 2) ^ nf :=
        mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
      nlinarith
    have hp2_nn : 0 ≤ ∏ i : Fin n, degSignProb u (!τ i) :=
      prod_degSignProb_nonneg (by linarith) hu1 (fun i => !τ i)
    have hΨpos : 0 ≤ Ψ (q * degSignSum τ + b) := by
      rw [← hΨ0]; exact hmono (by nlinarith)
    have hΨopp : -Ψ (q * degSignSum τ + b) ≤ Ψ (-(q * degSignSum τ) + b) := by
      rw [← hodd]; exact hmono (by linarith)
    nlinarith
  have hpair : ∀ σ : Fin n → Bool,
      0 ≤ (∏ i : Fin n, degSignProb u (σ i)) * Ψ (q * degSignSum σ + b) +
        (∏ i : Fin n, degSignProb u (!σ i)) * Ψ (q * degSignSum (fun i => !σ i) + b) := by
    intro σ
    rw [degSignSum_neg, mul_neg]
    rcases le_total 0 (degSignSum σ) with hs | hs
    · exact hge σ hs
    · have hns : 0 ≤ degSignSum (fun i => !σ i) := by rw [degSignSum_neg]; linarith
      have := hge (fun i => !σ i) hns
      simpa [degSignSum_neg, add_comm] using this
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun σ i => !σ i
      invFun := fun σ i => !σ i
      left_inv := fun σ => by ext i; simp
      right_inv := fun σ => by ext i; simp }
  have hdouble : 2 * signExpect n q u (fun x => Ψ (x + b)) =
      ∑ σ : Fin n → Bool,
        ((∏ i : Fin n, degSignProb u (σ i)) * Ψ (q * degSignSum σ + b) +
          (∏ i : Fin n, degSignProb u (!σ i)) * Ψ (q * degSignSum (fun i => !σ i) + b)) := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    exact (Equiv.sum_comp e (fun σ =>
      (∏ i : Fin n, degSignProb u (σ i)) * Ψ (q * degSignSum σ + b))).symm
  have hsum_nn : 0 ≤ ∑ σ : Fin n → Bool,
      ((∏ i : Fin n, degSignProb u (σ i)) * Ψ (q * degSignSum σ + b) +
        (∏ i : Fin n, degSignProb u (!σ i)) * Ψ (q * degSignSum (fun i => !σ i) + b)) :=
    Finset.sum_nonneg fun σ _ => hpair σ
  linarith

private lemma signExpect_succ_split (n : ℕ) (q u : ℝ) (K : ℝ → ℝ) :
    signExpect (n + 1) q u K =
      signExpect n q u (fun x => (1 + u) / 2 * K (x + q) + (1 - u) / 2 * K (x - q)) := by
  dsimp [signExpect]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)), Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro τ _
  simp only [Fintype.sum_bool, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
    Fin.cons_succ, degSignSum, Fin.sum_univ_succ, degSignProb, degSign]
  have hp : q * (1 + ∑ i : Fin n, if τ i = true then (1 : ℝ) else -1) =
      q * (∑ i : Fin n, if τ i = true then (1 : ℝ) else -1) + q := by ring
  have hm : q * (-1 + ∑ i : Fin n, if τ i = true then (1 : ℝ) else -1) =
      q * (∑ i : Fin n, if τ i = true then (1 : ℝ) else -1) - q := by ring
  simp only [ite_true, Bool.false_eq_true, ite_false, hp, hm]
  ring

private lemma signExpect_avg_le_succ {n : ℕ} {q u b : ℝ}
    (hq : 0 ≤ q) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hb : 0 ≤ b)
    {Φ : ℝ → ℝ} (heven : ∀ y, Φ (-y) = Φ y) (hdiff_mono : Monotone (fun y => Φ (y + q) - Φ (y - q))) :
    signExpect n q u (fun x => (Φ (x + b + q) + Φ (x + b - q)) / 2) ≤
      signExpect (n + 1) q u (fun x => Φ (x + b)) := by
  rw [signExpect_succ_split]
  have hodd : ∀ y, Φ (-y + q) - Φ (-y - q) = -(Φ (y + q) - Φ (y - q)) := fun y => by
    have h1 : Φ (-y + q) = Φ (y - q) := by rw [← heven]; congr 1; ring
    have h2 : Φ (-y - q) = Φ (y + q) := by rw [← heven]; congr 1; ring
    linarith
  have hnn := signExpect_nonneg_of_odd_mono (n := n) hq hu0 hu1 hb hodd hdiff_mono
  have hsub : signExpect n q u (fun x => (1 + u) / 2 * Φ (x + q + b) + (1 - u) / 2 * Φ (x - q + b)) -
      signExpect n q u (fun x => (Φ (x + b + q) + Φ (x + b - q)) / 2) =
      u / 2 * signExpect n q u (fun x => Φ (x + b + q) - Φ (x + b - q)) := by
    simp only [signExpect, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro σ _
    have h1 : q * degSignSum σ + q + b = q * degSignSum σ + b + q := by ring
    have h2 : q * degSignSum σ - q + b = q * degSignSum σ + b - q := by ring
    rw [h1, h2]; ring
  nlinarith

private lemma signExpect_deriv_sum_eq (n : ℕ) (q u : ℝ) (K : ℝ → ℝ) :
    ∑ σ : Fin (n + 1) → Bool,
      (∑ i : Fin (n + 1), (∏ j ∈ Finset.univ.erase i, degSignProb u (σ j)) * (degSign (σ i) / 2)) *
        K (q * degSignSum σ) =
    ((n + 1 : ℕ) : ℝ) * signExpect n q u (fun x => (K (x + q) - K (x - q)) / 2) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i : Fin (n + 1),
      ∑ σ : Fin (n + 1) → Bool,
        (∏ j ∈ Finset.univ.erase i, degSignProb u (σ j)) * (degSign (σ i) / 2) *
          K (q * degSignSum σ) =
      signExpect n q u (fun x => (K (x + q) - K (x - q)) / 2) := by
    intro i
    rw [← Equiv.sum_comp (insertNthBoolEquiv i), Fintype.sum_prod_type, Finset.sum_comm]
    dsimp [signExpect, insertNthBoolEquiv]
    apply Finset.sum_congr rfl; intro τ _
    have hprod : ∀ b : Bool,
        ∏ j ∈ Finset.univ.erase i,
          degSignProb u ((i.insertNth b τ : Fin (n + 1) → Bool) j) =
          ∏ k : Fin n, degSignProb u (τ k) := fun b => by
      rw [show Finset.univ.erase i = Finset.univ.image i.succAbove by ext j; simp]
      rw [Finset.prod_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
      apply Finset.prod_congr rfl; intro k _
      have hsucc : (i.insertNth b τ : Fin (n + 1) → Bool) (i.succAbove k) = τ k :=
        Fin.insertNth_apply_succAbove (α := fun _ => Bool) i b τ k
      rw [hsucc]
    have hsum : ∀ b : Bool, degSignSum (i.insertNth b τ) = degSign b + degSignSum τ := fun b => by
      dsimp only [degSignSum]
      rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
      congr 1; apply Finset.sum_congr rfl; intro k _
      rw [Fin.insertNth_apply_succAbove (α := fun _ => Bool)]
    rw [Finset.sum_pair (by decide : true ≠ false), hprod, hprod, hsum, hsum]
    have ht : (i.insertNth true τ : Fin (n + 1) → Bool) i = true := Fin.insertNth_apply_same _ _ _
    have hf : (i.insertNth false τ : Fin (n + 1) → Bool) i = false := Fin.insertNth_apply_same _ _ _
    simp only [ht, hf, degSign, ite_true, Bool.false_eq_true, ite_false]
    rw [show q * (1 + degSignSum τ) = q * degSignSum τ + q by ring,
      show q * (-1 + degSignSum τ) = q * degSignSum τ - q by ring]
    ring
  simp [hterm]

/-- Partition function `P_θ(u, b) = E_u[cosh(q S + b)^θ]`. -/
private def polyP (r : ℕ) (q θ u b : ℝ) : ℝ :=
  signExpect r q u (fun x => coshPow θ (x + b))

/-- Free energy `F_θ(u, b) = θ⁻¹ log P_θ(u, b)`. -/
private def freeF (r : ℕ) (q θ u b : ℝ) : ℝ :=
  θ⁻¹ * Real.log (polyP r q θ u b)

private lemma polyP_pos {r : ℕ} {q θ u b : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1) :
    0 < polyP r q θ u b :=
  signExpect_pos hu0 hu1 (fun x => coshPow_pos θ (x + b))

private lemma polyP_ge_one {r : ℕ} {q θ u b : ℝ} (hθ0 : 0 ≤ θ) (hu0 : -1 ≤ u) (hu1 : u ≤ 1) :
    1 ≤ polyP r q θ u b := by
  calc
    (1 : ℝ) = ∑ σ : Fin r → Bool, (∏ i : Fin r, degSignProb u (σ i)) * 1 := by
      simp [sum_prod_degSignProb]
    _ ≤ polyP r q θ u b := signExpect_mono hu0 hu1 (fun x => coshPow_ge_one hθ0 (x + b))

private lemma polyP_le_abs {r : ℕ} {q θ u b : ℝ}
    (hq : 0 ≤ q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hu0 : -1 ≤ u) (hu1 : u ≤ 1) :
    polyP r q θ u b ≤ polyP r q θ |u| |b| := by
  have hneg_b : ∀ u' b' : ℝ, 0 ≤ u' → u' ≤ 1 → 0 ≤ b' →
      polyP r q θ u' (-b') ≤ polyP r q θ u' b' := by
    intro u' b' hu'0 hu'1 hb'
    let Ψ : ℝ → ℝ := fun y => coshPow θ (y + b') - coshPow θ (y - b')
    have hodd : ∀ y, Ψ (-y) = -Ψ y := fun y => by
      dsimp [Ψ]
      have h1 : coshPow θ (-y + b') = coshPow θ (y - b') := by rw [← coshPow_neg]; congr 1; ring
      have h2 : coshPow θ (-y - b') = coshPow θ (y + b') := by rw [← coshPow_neg]; congr 1; ring
      linarith
    have hmono : Monotone Ψ := by
      intro y₁ y₂ hy
      apply le_of_hasDerivAt_Icc hy
        (g' := fun y => θ * Real.tanh (y + b') * coshPow θ (y + b') -
          θ * Real.tanh (y - b') * coshPow θ (y - b'))
      · intro y _
        exact (hasDerivAt_shift_add b' (hasDerivAt_coshPow θ (y + b'))).fun_sub
          (hasDerivAt_shift_sub b' (hasDerivAt_coshPow θ (y - b')))
      · intro y _
        exact sub_nonneg.mpr (monotone_coshPow_deriv hθ0 hθ1 (by linarith))
    have hnn := signExpect_nonneg_of_odd_mono (n := r) hq hu'0 hu'1 le_rfl hodd hmono
    have hdiff : polyP r q θ u' b' - polyP r q θ u' (-b') =
        signExpect r q u' (fun x => Ψ (x + 0)) := by
      simp only [polyP, signExpect, Ψ, add_zero, ← Finset.sum_sub_distrib, ← sub_eq_add_neg]
      apply Finset.sum_congr rfl; intro σ _; ring
    linarith
  have hflip : polyP r q θ (-u) (-b) = polyP r q θ u b := by
    rw [polyP, signExpect_neg_u, polyP]
    apply Finset.sum_congr rfl; intro σ _
    dsimp only; congr 1; rw [← coshPow_neg]; congr 1; ring
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg hu, abs_of_nonneg hb]
  · rw [abs_of_nonneg hu, abs_of_nonpos hb]
    simpa using hneg_b u (-b) hu hu1 (neg_nonneg.mpr hb)
  · rw [abs_of_nonpos hu, abs_of_nonneg hb, ← hflip]
    exact hneg_b (-u) b (neg_nonneg.mpr hu) (by linarith) hb
  · rw [abs_of_nonpos hu, abs_of_nonpos hb, hflip]

/-- Displacement bound on `F_θ(u, b)` from `(BB3)` for `r ≥ 2`. -/
private lemma freeF_displacement_le {r : ℕ} (hr : 2 ≤ r) {h θ u b : ℝ}
    (hh : 0 ≤ h) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hu0 : -1 ≤ u) (hu1 : u ≤ 1) :
    freeF r (h / (r : ℝ)) θ u b ≤
      freeF r (h / (r : ℝ)) θ 0 0 +
        (1 / 2) * (h ^ 2 * (1 - 1 / (r : ℝ)) * u ^ 2 + 2 * h * |u * b| + b ^ 2) := by
  set q : ℝ := h / (r : ℝ)
  have hrr : (0 : ℝ) < (r : ℝ) := by positivity
  have hq : 0 ≤ q := div_nonneg hh hrr.le
  suffices hpos : ∀ u' b' : ℝ, 0 ≤ u' → u' ≤ 1 → 0 ≤ b' →
      freeF r q θ u' b' ≤
        freeF r q θ 0 0 +
          (1 / 2) * (h ^ 2 * (1 - 1 / (r : ℝ)) * u' ^ 2 + 2 * h * (u' * b') + b' ^ 2) by
    have hP : polyP r q θ u b ≤ polyP r q θ |u| |b| := polyP_le_abs hq hθ0.le hθ1 hu0 hu1
    have hF : freeF r q θ u b ≤ freeF r q θ |u| |b| :=
      mul_le_mul_of_nonneg_left
        (Real.log_le_log (polyP_pos hu0 hu1) hP) (inv_nonneg.mpr hθ0.le)
    calc
      freeF r q θ u b ≤ freeF r q θ |u| |b| := hF
      _ ≤ _ := hpos |u| |b| (abs_nonneg u) (abs_le.mpr ⟨hu0, hu1⟩) (abs_nonneg b)
      _ = _ := by rw [sq_abs, sq_abs, abs_mul]
  intro u' b' hu'0 hu'1 hb'
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  let G' : ℝ → ℝ := fun t => θ * Real.tanh t * coshPow θ t
  let G'' : ℝ → ℝ := fun t => θ * (1 - (1 - θ) * Real.tanh t ^ 2) * coshPow θ t
  let Pu : ℝ → ℝ → ℝ := fun U B =>
    ((m + 2 : ℕ) : ℝ) * signExpect (m + 1) q U
      (fun x => (coshPow θ (x + B + q) - coshPow θ (x + B - q)) / 2)
  let Pb : ℝ → ℝ → ℝ := fun U B => signExpect (m + 2) q U (fun x => G' (x + B))
  let Puu : ℝ → ℝ → ℝ := fun U B =>
    ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
      signExpect m q U (fun x =>
        (coshPow θ (x + B + 2 * q) - 2 * coshPow θ (x + B) + coshPow θ (x + B - 2 * q)) / 4)
  let Pub : ℝ → ℝ → ℝ := fun U B =>
    ((m + 2 : ℕ) : ℝ) * signExpect (m + 1) q U (fun x => (G' (x + B + q) - G' (x + B - q)) / 2)
  let Pbb : ℝ → ℝ → ℝ := fun U B => signExpect (m + 2) q U (fun x => G'' (x + B))
  let ray : ℝ → ℝ := fun t => polyP (m + 2) q θ (t * u') (t * b')
  let ray' : ℝ → ℝ := fun t => u' * Pu (t * u') (t * b') + b' * Pb (t * u') (t * b')
  let ray'' : ℝ → ℝ := fun t =>
    u' ^ 2 * Puu (t * u') (t * b') + 2 * u' * b' * Pub (t * u') (t * b') +
      b' ^ 2 * Pbb (t * u') (t * b')
  have hchain_deriv : ∀ (n : ℕ) (K K' : ℝ → ℝ), (∀ y, HasDerivAt K (K' y) y) →
      ∀ t : ℝ, HasDerivAt (fun s => signExpect (n + 1) q (s * u') (fun x => K (x + s * b')))
        (u' * (((n + 1 : ℕ) : ℝ) * signExpect n q (t * u')
            (fun x => (K (x + t * b' + q) - K (x + t * b' - q)) / 2)) +
          b' * signExpect (n + 1) q (t * u') (fun x => K' (x + t * b'))) t := by
    intro n K K' hK t
    have hsum : HasDerivAt
        (fun s => ∑ σ : Fin (n + 1) → Bool,
          (∏ i : Fin (n + 1), degSignProb (s * u') (σ i)) * K (q * degSignSum σ + s * b'))
        (∑ σ : Fin (n + 1) → Bool,
          ((∑ i : Fin (n + 1), (∏ j ∈ Finset.univ.erase i, degSignProb (t * u') (σ j)) *
              (degSign (σ i) / 2 * u')) * K (q * degSignSum σ + t * b') +
            (∏ i : Fin (n + 1), degSignProb (t * u') (σ i)) *
              (K' (q * degSignSum σ + t * b') * b'))) t := by
      apply HasDerivAt.fun_sum; intro σ _
      have hp := hasDerivAt_finset_prod_fn Finset.univ
        (fun i s => degSignProb (s * u') (σ i)) (fun i _ => degSign (σ i) / 2 * u') t
        (fun i _ => by
          have := hasDerivAt_comp_fn (fun s => s * u') (hasDerivAt_degSignProb (t * u') (σ i))
            ((hasDerivAt_id' t).mul_const u')
          simpa using this)
      have hk : HasDerivAt (fun s => K (q * degSignSum σ + s * b'))
          (K' (q * degSignSum σ + t * b') * b') t := by
        have := hasDerivAt_comp_fn (fun s => q * degSignSum σ + s * b')
          (hK (q * degSignSum σ + t * b'))
          ((hasDerivAt_const t _).fun_add ((hasDerivAt_id' t).mul_const b'))
        simpa using this
      exact hp.fun_mul hk
    have hdu := signExpect_deriv_sum_eq n q (t * u') (fun x => K (x + t * b'))
    dsimp only [signExpect] at hdu ⊢
    convert hsum using 1
    have hcomm : ∑ σ : Fin n → Bool, (∏ i : Fin n, degSignProb (t * u') (σ i)) *
          ((K (q * degSignSum σ + t * b' + q) - K (q * degSignSum σ + t * b' - q)) / 2) =
        ∑ σ : Fin n → Bool, (∏ i : Fin n, degSignProb (t * u') (σ i)) *
          ((K (q * degSignSum σ + q + t * b') - K (q * degSignSum σ - q + t * b')) / 2) := by
      apply Finset.sum_congr rfl; intro σ _
      rw [show q * degSignSum σ + t * b' + q = q * degSignSum σ + q + t * b' by ring,
        show q * degSignSum σ + t * b' - q = q * degSignSum σ - q + t * b' by ring]
    rw [Finset.sum_add_distrib, hcomm, ← hdu]
    congr 1
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _
      rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
  have hray1 : ∀ t, HasDerivAt ray (ray' t) t :=
    fun t => hchain_deriv (m + 1) (coshPow θ) G' (hasDerivAt_coshPow θ) t
  have hray2 : ∀ t, HasDerivAt ray' (ray'' t) t := by
    intro t
    have h1 := hchain_deriv m
      (fun y => (coshPow θ (y + q) - coshPow θ (y - q)) / 2)
      (fun y => (G' (y + q) - G' (y - q)) / 2)
      (fun y => ((hasDerivAt_shift_add q (hasDerivAt_coshPow θ (y + q))).fun_sub
        (hasDerivAt_shift_sub q (hasDerivAt_coshPow θ (y - q)))).div_const 2) t
    have h2 := hchain_deriv (m + 1) G' G'' (hasDerivAt_coshPow_deriv θ) t
    have hcomb := ((h1.const_mul ((m + 2 : ℕ) : ℝ)).const_mul u').fun_add (h2.const_mul b')
    convert hcomb using 1
    dsimp [ray'', Puu, Pub, Pbb]
    have hsec : signExpect m q (t * u')
        (fun x => ((coshPow θ (x + t * b' + q + q) - coshPow θ (x + t * b' + q - q)) / 2 -
          (coshPow θ (x + t * b' - q + q) - coshPow θ (x + t * b' - q - q)) / 2) / 2) =
        signExpect m q (t * u')
          (fun x => (coshPow θ (x + t * b' + 2 * q) - 2 * coshPow θ (x + t * b') +
            coshPow θ (x + t * b' - 2 * q)) / 4) := by
      apply Finset.sum_congr rfl; intro σ _; dsimp only; congr 1
      have ha : q * degSignSum σ + t * b' + q + q = q * degSignSum σ + t * b' + 2 * q := by ring
      have hb : q * degSignSum σ + t * b' + q - q = q * degSignSum σ + t * b' := by ring
      have hc : q * degSignSum σ + t * b' - q + q = q * degSignSum σ + t * b' := by ring
      have hd : q * degSignSum σ + t * b' - q - q = q * degSignSum σ + t * b' - 2 * q := by ring
      rw [ha, hb, hc, hd]; ring
    rw [hsec]; ring
  have hPbb : ∀ U B, 0 ≤ U → U ≤ 1 → Pbb U B ≤ θ * polyP (m + 2) q θ U B := by
    intro U B hU0 hU1
    calc
      Pbb U B ≤ signExpect (m + 2) q U (fun x => θ * coshPow θ (x + B)) :=
        signExpect_mono (by linarith) hU1 fun x => by
          have : θ * coshPow θ (x + B) - G'' (x + B) =
              θ * (1 - θ) * Real.tanh (x + B) ^ 2 * coshPow θ (x + B) := by dsimp [G'']; ring
          have hnn : 0 ≤ θ * (1 - θ) * Real.tanh (x + B) ^ 2 * coshPow θ (x + B) :=
            mul_nonneg (mul_nonneg (mul_nonneg hθ0.le (by linarith)) (sq_nonneg _))
              (coshPow_pos θ _).le
          linarith
      _ = θ * polyP (m + 2) q θ U B := by
        simp [polyP, signExpect, Finset.mul_sum, mul_left_comm]
  have hG_diff_mono : Monotone (fun y => coshPow θ (y + q) - coshPow θ (y - q)) := by
    intro y₁ y₂ hy
    apply le_of_hasDerivAt_Icc hy (g' := fun y => G' (y + q) - G' (y - q))
      (fun y _ => (hasDerivAt_shift_add q (hasDerivAt_coshPow θ (y + q))).fun_sub
        (hasDerivAt_shift_sub q (hasDerivAt_coshPow θ (y - q))))
      (fun y _ => sub_nonneg.mpr (monotone_coshPow_deriv hθ0.le hθ1 (by linarith)))
  have hPub : ∀ U B, 0 ≤ U → U ≤ 1 → 0 ≤ B → Pub U B ≤ θ * h * polyP (m + 2) q θ U B := by
    intro U B hU0 hU1 hB
    have h1 : Pub U B ≤ ((m + 2 : ℕ) : ℝ) * (θ * q) *
        signExpect (m + 1) q U (fun x => (coshPow θ (x + B + q) + coshPow θ (x + B - q)) / 2) := by
      dsimp [Pub]; rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        signExpect (m + 1) q U (fun x => (G' (x + B + q) - G' (x + B - q)) / 2) ≤
            signExpect (m + 1) q U
              (fun x => θ * q * (coshPow θ (x + B + q) + coshPow θ (x + B - q)) / 2) :=
          signExpect_mono (by linarith) hU1 fun x =>
            coshPow_deriv_half_diff_le hθ0.le hθ1 hq (x + B)
        _ = θ * q * signExpect (m + 1) q U
              (fun x => (coshPow θ (x + B + q) + coshPow θ (x + B - q)) / 2) := by
          simp only [signExpect, Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
    have h2 : signExpect (m + 1) q U (fun x => (coshPow θ (x + B + q) + coshPow θ (x + B - q)) / 2) ≤
        polyP (m + 2) q θ U B :=
      signExpect_avg_le_succ (n := m + 1) hq hU0 hU1 hB (coshPow_neg θ) hG_diff_mono
    have hrq : ((m + 2 : ℕ) : ℝ) * (θ * q) = θ * h := by dsimp [q]; field_simp [hrr.ne']
    rw [hrq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hθ0.le hh))
  have hPuu : ∀ U B, 0 ≤ U → U ≤ 1 → 0 ≤ B →
      Puu U B ≤ θ * h ^ 2 * (1 - 1 / ((m + 2 : ℕ) : ℝ)) * polyP (m + 2) q θ U B := by
    intro U B hU0 hU1 hB
    let G1 : ℝ → ℝ := fun y => (coshPow θ (y + q) + coshPow θ (y - q)) / 2
    have hG1_even : ∀ y, G1 (-y) = G1 y := fun y => by
      dsimp [G1]
      have ha : coshPow θ (-y + q) = coshPow θ (y - q) := by rw [← coshPow_neg]; congr 1; ring
      have hb : coshPow θ (-y - q) = coshPow θ (y + q) := by rw [← coshPow_neg]; congr 1; ring
      linarith
    have hG1_dm : Monotone (fun y => G1 (y + q) - G1 (y - q)) := fun y₁ y₂ hy => by
      dsimp [G1]
      have h1 := hG_diff_mono (show y₁ + q ≤ y₂ + q by linarith)
      have h2 := hG_diff_mono (show y₁ - q ≤ y₂ - q by linarith)
      have heq1 : coshPow θ (y₁ + q - q) = coshPow θ (y₁ - q + q) := by congr 1; ring
      have heq2 : coshPow θ (y₂ + q - q) = coshPow θ (y₂ - q + q) := by congr 1; ring
      linarith
    have h1 : signExpect m q U
        (fun x => (coshPow θ (x + B + 2 * q) + 2 * coshPow θ (x + B) +
          coshPow θ (x + B - 2 * q)) / 4) =
        signExpect m q U (fun x => (G1 (x + B + q) + G1 (x + B - q)) / 2) := by
      apply Finset.sum_congr rfl; intro σ _; congr 1; dsimp [G1]
      have ha : q * degSignSum σ + B + q + q = q * degSignSum σ + B + 2 * q := by ring
      have hb : q * degSignSum σ + B + q - q = q * degSignSum σ + B := by ring
      have hc : q * degSignSum σ + B - q + q = q * degSignSum σ + B := by ring
      have hd : q * degSignSum σ + B - q - q = q * degSignSum σ + B - 2 * q := by ring
      rw [ha, hb, hc, hd]; ring
    have hstep1 := signExpect_avg_le_succ (n := m) hq hU0 hU1 hB hG1_even hG1_dm
    have hstep2 := signExpect_avg_le_succ (n := m + 1) hq hU0 hU1 hB (coshPow_neg θ) hG_diff_mono
    have hle_exp : signExpect m q U
        (fun x => (coshPow θ (x + B + 2 * q) - 2 * coshPow θ (x + B) +
          coshPow θ (x + B - 2 * q)) / 4) ≤
        θ * q ^ 2 * polyP (m + 2) q θ U B := by
      calc
        _ ≤ signExpect m q U (fun x => θ * q ^ 2 *
            ((coshPow θ (x + B + 2 * q) + 2 * coshPow θ (x + B) +
              coshPow θ (x + B - 2 * q)) / 4)) :=
          signExpect_mono (by linarith) hU1 fun x => by
            linarith [coshPow_second_diff_le hθ0.le hθ1 hq (x + B)]
        _ = θ * q ^ 2 * signExpect m q U (fun x =>
            (coshPow θ (x + B + 2 * q) + 2 * coshPow θ (x + B) +
              coshPow θ (x + B - 2 * q)) / 4) := by
          simp only [signExpect, Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ _; ring
        _ ≤ θ * q ^ 2 * polyP (m + 2) q θ U B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [h1]; exact hstep1.trans hstep2
    have hcoeff : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (θ * q ^ 2) =
        θ * h ^ 2 * (1 - 1 / ((m + 2 : ℕ) : ℝ)) := by
      dsimp [q]; field_simp [hrr.ne']; push_cast; ring
    calc
      Puu U B ≤ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (θ * q ^ 2 * polyP (m + 2) q θ U B) :=
        mul_le_mul_of_nonneg_left hle_exp (by positivity)
      _ = θ * h ^ 2 * (1 - 1 / ((m + 2 : ℕ) : ℝ)) * polyP (m + 2) q θ U B := by
        rw [← mul_assoc, hcoeff]
  let C : ℝ := h ^ 2 * (1 - 1 / ((m + 2 : ℕ) : ℝ)) * u' ^ 2 + 2 * h * (u' * b') + b' ^ 2
  have hray_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ray t := fun t ht =>
    polyP_pos (by nlinarith [ht.1, ht.2]) (by nlinarith [ht.1, ht.2])
  have hray'0 : ray' 0 = 0 := by
    have hPu0 : Pu 0 0 = 0 := by
      dsimp [Pu]
      rw [signExpect_zero_odd q (K := fun x =>
        (coshPow θ (x + 0 + q) - coshPow θ (x + 0 - q)) / 2) (fun x => by
        have ha : coshPow θ (-x + 0 + q) = coshPow θ (x + 0 - q) := by rw [← coshPow_neg]; congr 1; ring
        have hb : coshPow θ (-x + 0 - q) = coshPow θ (x + 0 + q) := by rw [← coshPow_neg]; congr 1; ring
        linarith), mul_zero]
    have hPb0 : Pb 0 0 = 0 :=
      signExpect_zero_odd q (K := fun x => G' (x + 0)) (fun x => by
        dsimp [G']; simp [Real.tanh_neg, coshPow_neg])
    simp [ray', hPu0, hPb0]
  have hφ'_np : ∀ t ∈ Set.Icc (0 : ℝ) 1, ray' t / ray t - θ * C * t ≤ 0 := fun t ht => by
    have h := ge_of_hasDerivAt_Icc (g := fun s => ray' s / ray s - θ * C * s)
      (g' := fun s => (ray'' s * ray s - ray' s ^ 2) / ray s ^ 2 - θ * C) ht.1
      (fun s hs => by
        have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        convert ((hray2 s).fun_div (hray1 s) (hray_pos s hsm).ne').fun_sub
          ((hasDerivAt_id' s).const_mul (θ * C)) using 1; ring)
      (fun s hs => by
        have hsm : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hU0 : 0 ≤ s * u' := mul_nonneg hsm.1 hu'0
        have hU1 : s * u' ≤ 1 := by nlinarith [hsm.1, hsm.2]
        have hB0 : 0 ≤ s * b' := mul_nonneg hsm.1 hb'
        have hrp := hray_pos s hsm
        have h2b : ray'' s ≤ θ * C * ray s := by
          dsimp [ray'', C, ray]
          nlinarith [mul_le_mul_of_nonneg_left (hPuu (s * u') (s * b') hU0 hU1 hB0) (sq_nonneg u'),
            mul_le_mul_of_nonneg_left (hPub (s * u') (s * b') hU0 hU1 hB0)
              (show 0 ≤ 2 * u' * b' by nlinarith),
            mul_le_mul_of_nonneg_left (hPbb (s * u') (s * b') hU0 hU1) (sq_nonneg b')]
        rw [sub_nonpos, div_le_iff₀ (sq_pos_of_pos hrp)]
        nlinarith [sq_nonneg (ray' s)])
    simp only [hray'0, zero_div, mul_zero, sub_zero] at h
    exact h
  have hφ_le := ge_of_hasDerivAt_Icc (g := fun s => Real.log (ray s) - θ * C / 2 * s ^ 2)
    (g' := fun s => ray' s / ray s - θ * C * s) zero_le_one
    (fun s hs => by
      have hl : HasDerivAt (fun y => Real.log (ray y)) (ray' s / ray s) s :=
        (hray1 s).log (hray_pos s hs).ne'
      convert hl.fun_sub ((hasDerivAt_pow 2 s).const_mul (θ * C / 2)) using 1; ring)
    hφ'_np
  simp only [ray, one_mul, zero_mul, one_pow, zero_pow two_ne_zero, mul_zero, sub_zero] at hφ_le
  have hlog_le : Real.log (polyP (m + 2) q θ u' b') ≤
      Real.log (polyP (m + 2) q θ 0 0) + θ * (1 / 2 * C) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hθ0.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul] at hmul
  exact hmul

/-- First part of `(BB2)`: quadratic transfer inequality for `F_θ`. -/
private lemma freeF_bb2_first {r l : ℕ} (hr : 2 ≤ r) (hl1 : 1 ≤ l) (hlr : l ≤ r)
    {τ u v : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000) (hu0 : -1 ≤ u) (hu1 : u ≤ 1) :
    let ξ : ℝ := (l : ℝ) / ((r : ℝ) + (l : ℝ))
    let B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
    let D : ℝ := 1 + τ * ξ
    let θ : ℝ := D / B
    let h : ℝ := if r = 2 then 11 / 20 else 1 / 2 - τ
    let w : ℝ := h * Real.sqrt (1 - 1 / (r : ℝ))
    let k : ℝ := w / 2
    freeF r (h / (r : ℝ)) θ u (w * v) - w * v ^ 2 ≤
      freeF r (h / (r : ℝ)) θ 0 0 + k * u ^ 2 - D * k * v ^ 2 := by
  intro ξ B D θ h w k
  have hrr : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hlr' : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
  have hl1' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have hrl_ne : (r : ℝ) + (l : ℝ) ≠ 0 := by linarith
  have hξ0 : 0 < ξ := by dsimp [ξ]; positivity
  have hξ1 : ξ ≤ 1 / 2 := by
    dsimp [ξ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hB1 : 1 < B := by dsimp [B]; rw [one_lt_div (by positivity)]; linarith
  have hBinv : 1 / B = 1 - ξ := by dsimp [B, ξ]; field_simp [hr_ne, hrl_ne]; ring
  have hD1 : 1 < D := by dsimp [D]; nlinarith
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ_eq : 1 - θ = (1 - τ) * ξ + τ * ξ ^ 2 := by
    have : θ = D * (1 - ξ) := by rw [show θ = D * (1 / B) by ring, hBinv]
    rw [this]; dsimp [D]; ring
  have hθ1 : θ ≤ 1 := by nlinarith [sq_nonneg ξ]
  have hh0 : 0 ≤ h := by dsimp [h]; split_ifs <;> linarith
  have hrsub : 0 < 1 - 1 / (r : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hw_sq : w ^ 2 = h ^ 2 * (1 - 1 / (r : ℝ)) := by
    dsimp [w]; rw [mul_pow, Real.sq_sqrt hrsub.le]
  have hw0 : 0 ≤ w := mul_nonneg hh0 (Real.sqrt_nonneg _)
  have hk0 : 0 ≤ k := by dsimp [k]; linarith
  have hwh : w + h ≤ 2 - D := by
    by_cases hr2 : r = 2
    · subst hr2
      have hh' : h = 11 / 20 := by simp [h]
      have hw' : w ^ 2 = 121 / 800 := by rw [hw_sq, hh']; norm_num
      have hD' : D ≤ 2001 / 2000 := by dsimp [D]; nlinarith
      have hwle : w ≤ 899 / 2000 := by nlinarith
      linarith
    · have hh' : h = 1 / 2 - τ := by simp [h, hr2]
      have hsq : w ≤ h := by
        have h1 : Real.sqrt (1 - 1 / (r : ℝ)) ≤ 1 := by
          rw [Real.sqrt_le_one, sub_le_self_iff]; positivity
        dsimp [w]; nlinarith
      have hD2 : 1 - τ / 2 ≤ 2 - D := by dsimp [D]; nlinarith
      linarith
  have hdisp := freeF_displacement_le hr hh0 hθ0 hθ1 hu0 hu1 (b := w * v)
  have habs : 2 * |u * (w * v)| ≤ w * (u ^ 2 + v ^ 2) := by
    rw [← mul_assoc, abs_mul, abs_mul, abs_of_nonneg hw0]
    have h2 := two_mul_le_add_sq |u| |v|
    rw [sq_abs, sq_abs] at h2
    nlinarith
  have hmid : (1 / 2) * (h ^ 2 * (1 - 1 / (r : ℝ)) * u ^ 2 + 2 * h * |u * (w * v)| + (w * v) ^ 2) -
      w * v ^ 2 ≤ k * (w + h) * u ^ 2 - k * (2 - (w + h)) * v ^ 2 := by
    rw [← hw_sq]
    have hhw : 2 * h * |u * (w * v)| ≤ h * (w * (u ^ 2 + v ^ 2)) := by
      have := mul_le_mul_of_nonneg_left habs hh0; linarith only [this]
    have hk2 : w = 2 * k := by dsimp [k]; ring
    have heq : k * (w + h) * u ^ 2 - k * (2 - (w + h)) * v ^ 2 =
        (1 / 2) * (w ^ 2 * u ^ 2 + h * (w * (u ^ 2 + v ^ 2)) + (w * v) ^ 2) - w * v ^ 2 := by
      rw [hk2]; ring
    linarith only [hhw, heq]
  have hku : k * (w + h) * u ^ 2 ≤ k * u ^ 2 := by
    have : k * (w + h) ≤ k * 1 := mul_le_mul_of_nonneg_left (by linarith only [hwh, hD1]) hk0
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) (sq_nonneg u)
  have hkv : D * k * v ^ 2 ≤ k * (2 - (w + h)) * v ^ 2 := by
    have : k * D ≤ k * (2 - (w + h)) := mul_le_mul_of_nonneg_left (by linarith only [hwh]) hk0
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) (sq_nonneg v)
  linarith only [hdisp, hmid, hku, hkv]

/-- Convexity gap: if `J 0 = 0` and `J'' ≥ m₀` on `[0, 1]`, then `J 1 - J θ / θ ≥ (1 - θ) m₀ / 2`. -/
private lemma convex_cgf_gap {J J' J'' : ℝ → ℝ} {m₀ θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hJ0 : J 0 = 0)
    (hd1 : ∀ t, HasDerivAt J (J' t) t) (hd2 : ∀ t, HasDerivAt J' (J'' t) t)
    (hlb : ∀ t ∈ Set.Icc (0 : ℝ) 1, m₀ ≤ J'' t) :
    (1 - θ) * m₀ / 2 ≤ J 1 - J θ / θ := by
  let K : ℝ → ℝ := fun t => J t - m₀ * t ^ 2 / 2
  have hKd : ∀ t, HasDerivAt K (J' t - m₀ * t) t := fun t => by
    convert (hd1 t).fun_sub (((hasDerivAt_pow 2 t).const_mul m₀).div_const 2) using 1; ring
  have hKconv : ConvexOn ℝ (Set.Icc 0 1) K := by
    apply convexOn_of_deriv2_nonneg (convex_Icc 0 1)
    · exact fun t _ => (hKd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hKd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [show deriv K = fun s => J' s - m₀ * s from funext fun s => (hKd s).deriv]
      exact ((hd2 t).fun_sub ((hasDerivAt_id' t).const_mul m₀)).differentiableAt.differentiableWithinAt
    · intro t ht
      change 0 ≤ deriv (deriv K) t
      rw [show deriv K = fun s => J' s - m₀ * s from funext fun s => (hKd s).deriv]
      have h2 : HasDerivAt (fun s => J' s - m₀ * s) (J'' t - m₀) t := by
        simpa using (hd2 t).fun_sub ((hasDerivAt_id' t).const_mul m₀)
      rw [h2.deriv]; linarith [hlb t (interior_subset ht)]
  have hcomb := hKconv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    (show 0 ≤ 1 - θ by linarith) hθ0.le (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, K, hJ0, zero_pow two_ne_zero,
    one_pow, zero_div, sub_zero] at hcomb
  have hdiv := div_le_div_of_nonneg_right hcomb hθ0.le
  field_simp [hθ0.ne'] at hdiv ⊢
  linarith

private lemma signExpect_zero_exp (n : ℕ) (q : ℝ) :
    signExpect n q 0 Real.exp = Real.cosh q ^ n := by
  induction n with
  | zero => simp [signExpect, degSignSum]
  | succ k ih =>
    rw [signExpect_succ_split]
    have : signExpect k q 0 (fun x => (1 + 0) / 2 * Real.exp (x + q) +
        (1 - 0) / 2 * Real.exp (x - q)) = Real.cosh q * signExpect k q 0 Real.exp := by
      simp only [signExpect, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _
      rw [Real.exp_add, Real.exp_sub, Real.cosh_eq, Real.exp_neg]; ring
    rw [this, ih, pow_succ']

private lemma signExpect_zero_cosh (n : ℕ) (q : ℝ) :
    signExpect n q 0 Real.cosh = Real.cosh q ^ n := by
  have h1 : signExpect n q 0 Real.cosh =
      (signExpect n q 0 Real.exp + signExpect n (-q) 0 Real.exp) / 2 := by
    simp only [signExpect, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro σ _
    rw [Real.cosh_eq, neg_mul]; ring
  rw [h1, signExpect_zero_exp, signExpect_zero_exp, Real.cosh_neg]; ring

private lemma signExpect_zero_sq (n : ℕ) (q : ℝ) :
    signExpect n q 0 (fun x => x ^ 2) = (n : ℝ) * q ^ 2 := by
  induction n with
  | zero => simp [signExpect, degSignSum]
  | succ k ih =>
    rw [signExpect_succ_split]
    have : signExpect k q 0 (fun x => (1 + 0) / 2 * (x + q) ^ 2 + (1 - 0) / 2 * (x - q) ^ 2) =
        signExpect k q 0 (fun x => x ^ 2) + q ^ 2 * ∑ σ : Fin k → Bool,
          ∏ i : Fin k, degSignProb 0 (σ i) := by
      simp only [signExpect, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro σ _; ring
    rw [this, ih, sum_prod_degSignProb, Nat.cast_succ]; ring

/-- General `(BB4)` lower bound for `r ≥ 3`: Bessel variance helper. -/
private lemma card_lt_pairs_real (r : ℕ) (hr : 1 ≤ r) :
    (((Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2).card : ℕ) : ℝ) =
      (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  let pairs : Finset (Fin r × Fin r) := Finset.univ.filter fun p => p.1 < p.2
  let rev : Finset (Fin r × Fin r) := Finset.univ.filter fun p => p.2 < p.1
  let off : Finset (Fin r × Fin r) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hdisj : Disjoint pairs rev := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hunion : pairs ∪ rev = off := by
    ext ⟨a, b⟩; simp only [pairs, rev, off, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun h => h.elim ne_of_lt ne_of_gt, fun h => lt_or_gt_of_ne h⟩
  have hrc : rev.card = pairs.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp; simpa [rev, pairs] using hp
    · intro _ _ _ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp; exact ⟨(p.2, p.1), by simpa [rev, pairs] using hp, rfl⟩
  have hdiag : (Finset.univ.filter fun p : Fin r × Fin r => p.1 = p.2).card = r := by
    rw [show (Finset.univ.filter fun p : Fin r × Fin r => p.1 = p.2) =
        Finset.univ.image (fun i : Fin r => (i, i)) by ext ⟨a, b⟩; simp [eq_comm],
      Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      Finset.card_univ, Fintype.card_fin]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r × Fin r))) (p := fun p => p.1 = p.2)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at htot
  have hoff_eq : (Finset.univ.filter fun p : Fin r × Fin r => ¬ p.1 = p.2) = off := rfl
  rw [hoff_eq] at htot
  have hu : pairs.card + rev.card = off.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hrr_eq : r * r = r * (r - 1) + r := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have h2 : 2 * pairs.card = r * (r - 1) := by omega
  have h2r : (2 : ℝ) * (pairs.card : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) h2
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one] at h
    simpa using h
  linarith

private lemma logCosh_fourier_coeff_ge {r : ℕ} (hr : 2 ≤ r) {q : ℝ} (hq : 0 ≤ q)
    {i j : Fin r} (hij : i < j) :
    q ^ 2 * (1 - (r : ℝ) * q ^ 2) ≤
      ∑ σ : Fin r → Bool, (2 : ℝ)⁻¹ ^ r * logCosh (q * degSignSum σ) *
        (degSign (σ i) * degSign (σ j)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 2 := ⟨r - 2, by omega⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hij)
  have hcoeff_eq : ∑ σ : Fin (m + 2) → Bool, (2 : ℝ)⁻¹ ^ (m + 2) * logCosh (q * degSignSum σ) *
      (degSign (σ i) * degSign (σ (i.succAbove k))) =
      signExpect m q 0
        (fun x => (logCosh (x + 2 * q) - 2 * logCosh x + logCosh (x - 2 * q)) / 4) := by
    rw [← Equiv.sum_comp (insertNthBoolEquiv i), Fintype.sum_prod_type, Finset.sum_comm]
    rw [← Equiv.sum_comp (insertNthBoolEquiv k), Fintype.sum_prod_type, Finset.sum_comm]
    dsimp only [signExpect, insertNthBoolEquiv, Equiv.coe_fn_mk]
    apply Finset.sum_congr rfl; intro ρ _
    have hμ' : (2 : ℝ)⁻¹ ^ (m + 2) = (∏ t : Fin m, degSignProb 0 (ρ t)) * (1 / 4) := by
      simp only [degSignProb_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
      ring
    have hss : ∀ b₁ b₂ : Bool,
        degSignSum (i.insertNth b₁ (k.insertNth b₂ ρ)) =
          degSign b₁ + degSign b₂ + degSignSum ρ := fun b₁ b₂ => by
      dsimp only [degSignSum]
      rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
      have h1 : ∀ t : Fin (m + 1), degSign ((i.insertNth b₁ (k.insertNth b₂ ρ) : Fin (m + 2) → Bool)
          (i.succAbove t)) = degSign ((k.insertNth b₂ ρ : Fin (m + 1) → Bool) t) := fun t => by
        rw [Fin.insertNth_apply_succAbove]
      simp_rw [h1]
      rw [Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same]
      have h2 : ∀ t : Fin m, degSign ((k.insertNth b₂ ρ : Fin (m + 1) → Bool) (k.succAbove t)) =
          degSign (ρ t) := fun t => by rw [Fin.insertNth_apply_succAbove]
      simp_rw [h2]; ring
    have ha1 : ∀ b₁ b₂ : Bool,
        (i.insertNth b₁ (k.insertNth b₂ ρ) : Fin (m + 2) → Bool) i = b₁ := fun _ _ =>
      Fin.insertNth_apply_same _ _ _
    have ha2 : ∀ b₁ b₂ : Bool,
        (i.insertNth b₁ (k.insertNth b₂ ρ) : Fin (m + 2) → Bool) (i.succAbove k) = b₂ := fun _ _ => by
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [hss, ha1, ha2, hμ', degSign, ite_true, Bool.false_eq_true, ite_false]
    rw [show q * (1 + 1 + degSignSum ρ) = q * degSignSum ρ + 2 * q by ring,
      show q * (1 + -1 + degSignSum ρ) = q * degSignSum ρ by ring,
      show q * (-1 + 1 + degSignSum ρ) = q * degSignSum ρ by ring,
      show q * (-1 + -1 + degSignSum ρ) = q * degSignSum ρ - 2 * q by ring]
    ring
  rw [hcoeff_eq]
  have hrm : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  have hle1 : q ^ 2 * (1 - ((m + 2 : ℕ) : ℝ) * q ^ 2) ≤ q ^ 2 * (1 - ((m : ℝ) + 2 / 3) * q ^ 2) := by
    rw [hrm]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg q]) (sq_nonneg q)
  have hexp : signExpect m q 0 (fun x => q ^ 2 * (1 - x ^ 2 - 2 / 3 * q ^ 2)) =
      q ^ 2 * (1 - ((m : ℝ) + 2 / 3) * q ^ 2) := by
    have h1 : signExpect m q 0 (fun x => q ^ 2 * (1 - x ^ 2 - 2 / 3 * q ^ 2)) =
        q ^ 2 * (1 - 2 / 3 * q ^ 2) * (∑ σ : Fin m → Bool, ∏ t : Fin m, degSignProb 0 (σ t)) -
          q ^ 2 * signExpect m q 0 (fun x => x ^ 2) := by
      simp only [signExpect, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro σ _; ring
    rw [h1, sum_prod_degSignProb, signExpect_zero_sq]; ring
  exact hle1.trans (hexp.symm.trans_le
    (signExpect_mono (by norm_num) (by norm_num) fun x => logCosh_second_diff_ge x q hq))

private lemma walsh_pair_ortho {r : ℕ} (p₁ p₂ : Fin r × Fin r)
    (h1lt : p₁.1 < p₁.2) (h2lt : p₂.1 < p₂.2) (hne : p₁ ≠ p₂) :
    ∑ σ : Fin r → Bool, (2 : ℝ)⁻¹ ^ r *
      ((degSign (σ p₁.1) * degSign (σ p₁.2)) * (degSign (σ p₂.1) * degSign (σ p₂.2))) = 0 := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 p₁.1
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨a, f, hf_eq, hf_upd⟩ : ∃ a : Fin (m + 1), ∃ f : (Fin (m + 1) → Bool) → ℝ,
      (∀ σ, (degSign (σ p₁.1) * degSign (σ p₁.2)) *
          (degSign (σ p₂.1) * degSign (σ p₂.2)) = degSign (σ a) * f σ) ∧
      (∀ σ b, f (Function.update σ a b) = f σ) := by
    by_cases h11 : p₁.1 = p₂.1
    · refine ⟨p₁.2, fun σ => degSign (σ p₂.2), fun σ => ?_, fun σ b => ?_⟩
      · rw [h11]
        have hs : degSign (σ p₂.1) ^ 2 = 1 := degSign_sq _
        rw [show degSign (σ p₂.1) * degSign (σ p₁.2) * (degSign (σ p₂.1) * degSign (σ p₂.2)) =
          degSign (σ p₂.1) ^ 2 * (degSign (σ p₁.2) * degSign (σ p₂.2)) by ring, hs, one_mul]
      · simp [Function.update_of_ne (fun h => hne (Prod.ext h11 h.symm))]
    · by_cases h12 : p₁.1 < p₂.1
      · refine ⟨p₁.1, fun σ => degSign (σ p₁.2) * degSign (σ p₂.1) * degSign (σ p₂.2),
          fun σ => by ring, fun σ b => by
            simp [Function.update_of_ne (ne_of_gt h1lt), Function.update_of_ne (ne_of_gt h12),
              Function.update_of_ne (ne_of_gt (lt_trans h12 h2lt))]⟩
      · have h21 : p₂.1 < p₁.1 := lt_of_le_of_ne (not_lt.mp h12) (Ne.symm h11)
        refine ⟨p₂.1, fun σ => degSign (σ p₁.1) * degSign (σ p₁.2) * degSign (σ p₂.2),
          fun σ => by ring, fun σ b => by
            simp [Function.update_of_ne (ne_of_gt h21),
              Function.update_of_ne (ne_of_gt (lt_trans h21 h1lt)),
              Function.update_of_ne (ne_of_gt h2lt)]⟩
  rw [← Equiv.sum_comp (insertNthBoolEquiv a), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero; intro τ _
  dsimp only [insertNthBoolEquiv, Equiv.coe_fn_mk]
  rw [Fintype.sum_bool, hf_eq, hf_eq, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  have hfu : f (a.insertNth false τ) = f (a.insertNth true τ) := by
    have hupd : (a.insertNth false τ : Fin (m + 1) → Bool) =
        Function.update (a.insertNth true τ) a false := by
      ext idx; by_cases hia : idx = a
      · subst hia; simp [Fin.insertNth_apply_same]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hia
        rw [Function.update_of_ne hia, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rw [hupd, hf_upd]
  rw [hfu]; simp only [degSign, ite_true, Bool.false_eq_true, ite_false]; ring

private lemma walsh_single_pair_zero {r : ℕ} {i j : Fin r} (hij : i ≠ j) :
    ∑ σ : Fin r → Bool, (2 : ℝ)⁻¹ ^ r * (degSign (σ i) * degSign (σ j)) = 0 := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 i
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  rw [← Equiv.sum_comp (insertNthBoolEquiv i), Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_eq_zero; intro τ _
  dsimp only [insertNthBoolEquiv, Equiv.coe_fn_mk]
  rw [Fintype.sum_bool, Fin.insertNth_apply_same, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  simp only [degSign, ite_true, Bool.false_eq_true, ite_false]; ring

private lemma logCosh_var_ge {r : ℕ} (hr : 2 ≤ r) {q : ℝ} (hq : 0 ≤ q) (hrq : (r : ℝ) * q ^ 2 ≤ 1) :
    let Y : (Fin r → Bool) → ℝ := fun σ => logCosh (q * degSignSum σ)
    let Ybar : ℝ := ∑ σ : Fin r → Bool, (2 : ℝ)⁻¹ ^ r * Y σ
    (r : ℝ) * ((r : ℝ) - 1) / 2 * (q ^ 2 * (1 - (r : ℝ) * q ^ 2)) ^ 2 ≤
      ∑ σ : Fin r → Bool, (2 : ℝ)⁻¹ ^ r * (Y σ - Ybar) ^ 2 := by
  intro Y Ybar
  let μ : ℝ := (2 : ℝ)⁻¹ ^ r
  have hμ0 : 0 ≤ μ := by dsimp [μ]; positivity
  have hμ_sum : ∑ _σ : Fin r → Bool, μ = 1 := by simp [μ]
  let pairs : Finset (Fin r × Fin r) := Finset.univ.filter fun p => p.1 < p.2
  set c₀ : ℝ := q ^ 2 * (1 - (r : ℝ) * q ^ 2)
  have hc₀ : 0 ≤ c₀ := mul_nonneg (sq_nonneg q) (by linarith)
  let S : (Fin r → Bool) → ℝ := fun σ => ∑ p ∈ pairs, degSign (σ p.1) * degSign (σ p.2)
  have hnn : 0 ≤ ∑ σ : Fin r → Bool, μ * (Y σ - Ybar - c₀ * S σ) ^ 2 :=
    Finset.sum_nonneg fun σ _ => mul_nonneg hμ0 (sq_nonneg _)
  have hS0 : ∑ σ : Fin r → Bool, μ * S σ = 0 := by
    simp_rw [S, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun p hp => walsh_single_pair_zero (ne_of_lt (Finset.mem_filter.mp hp).2)
  have hS2 : ∑ σ : Fin r → Bool, μ * S σ ^ 2 = (pairs.card : ℝ) := by
    have hexp : ∀ σ, μ * S σ ^ 2 = ∑ p₁ ∈ pairs, ∑ p₂ ∈ pairs,
        μ * ((degSign (σ p₁.1) * degSign (σ p₁.2)) * (degSign (σ p₂.1) * degSign (σ p₂.2))) := by
      intro σ; simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro p₁ _; apply Finset.sum_congr rfl; intro p₂ _; ring
    simp_rw [hexp]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := pairs)]
    have hinner : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, ∑ σ : Fin r → Bool,
        μ * ((degSign (σ p₁.1) * degSign (σ p₁.2)) * (degSign (σ p₂.1) * degSign (σ p₂.2))) =
        if p₁ = p₂ then (1 : ℝ) else 0 := by
      intro p₁ hp₁ p₂ hp₂; split_ifs with heq
      · subst heq
        have h1 : ∀ σ : Fin r → Bool, (degSign (σ p₁.1) * degSign (σ p₁.2)) *
            (degSign (σ p₁.1) * degSign (σ p₁.2)) = 1 := fun σ => by
          have a := degSign_sq (σ p₁.1); have b := degSign_sq (σ p₁.2); nlinarith
        simp [h1, hμ_sum]
      · exact walsh_pair_ortho p₁ p₂ (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2 heq
    rw [Finset.sum_congr rfl fun p₁ hp₁ => Finset.sum_congr rfl fun p₂ hp₂ => hinner p₁ hp₁ p₂ hp₂]
    simp
  have hYS : (pairs.card : ℝ) * c₀ ≤ ∑ σ : Fin r → Bool, μ * Y σ * S σ := by
    simp_rw [S, Finset.mul_sum]; rw [Finset.sum_comm]
    calc (pairs.card : ℝ) * c₀ = ∑ _p ∈ pairs, c₀ := by simp
      _ ≤ _ := Finset.sum_le_sum fun p hp =>
        logCosh_fourier_coeff_ge hr hq (Finset.mem_filter.mp hp).2
  have hexpand : ∑ σ : Fin r → Bool, μ * (Y σ - Ybar - c₀ * S σ) ^ 2 =
      (∑ σ : Fin r → Bool, μ * (Y σ - Ybar) ^ 2) - 2 * c₀ * (∑ σ, μ * Y σ * S σ) +
        2 * c₀ * Ybar * (∑ σ, μ * S σ) + c₀ ^ 2 * (∑ σ, μ * S σ ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro σ _; ring
  rw [hexpand, hS0, hS2] at hnn
  have hsq_eq : 2 * c₀ * ((pairs.card : ℝ) * c₀) = 2 * ((pairs.card : ℝ) * c₀ ^ 2) := by ring
  have hsq_eq2 : c₀ ^ 2 * (pairs.card : ℝ) = (pairs.card : ℝ) * c₀ ^ 2 := mul_comm _ _
  have hpc := card_lt_pairs_real r (by omega)
  have hmul : 2 * c₀ * ((pairs.card : ℝ) * c₀) ≤ 2 * c₀ * (∑ σ, μ * Y σ * S σ) :=
    mul_le_mul_of_nonneg_left hYS (by linarith only [hc₀])
  have hnn' : 0 ≤ (∑ σ : Fin r → Bool, (2 : ℝ)⁻¹ ^ r * (Y σ - Ybar) ^ 2) - 2 * c₀ * (∑ σ, μ * Y σ * S σ) + 2 * c₀ * Ybar * 0 + c₀ ^ 2 * (pairs.card : ℝ) := hnn
  rw [← hpc]
  linarith only [hnn', hmul, hsq_eq, hsq_eq2]

/-- General `(BB4)` lower bound for `r ≥ 3`. -/
private lemma freeF_bb4_ge_three {r l : ℕ} (hr : 3 ≤ r) (hl1 : 1 ≤ l) (hlr : l ≤ r)
    {c τ h : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000) (hc0 : 0 < c) (hc1 : c ≤ 1 / 8)
    (hh0 : 0 < h) (hh1 : h ≤ 1) :
    let ξ : ℝ := (l : ℝ) / ((r : ℝ) + (l : ℝ))
    let B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
    let D : ℝ := 1 + τ * ξ
    let θ : ℝ := D / B
    let α : ℝ := 1 / (r : ℝ) - c * ξ / (r : ℝ) ^ 2
    h ^ 2 * ξ / (2 * (r : ℝ) ^ 2) *
        ((1 - τ) * (h ^ 2 / 2) * (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3 - c) ≤
      logCosh (α * h) / α - freeF r (h / (r : ℝ)) θ 0 0 := by
  intro ξ B D θ α
  set q : ℝ := h / (r : ℝ)
  have hrr : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrr0 : (0 : ℝ) < (r : ℝ) := by linarith
  have hq : 0 ≤ q := div_nonneg hh0.le hrr0.le
  have hξ0 : 0 < ξ := by dsimp [ξ]; positivity
  have hξ1 : ξ ≤ 1 / 2 := by
    have : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
    dsimp [ξ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hB1 : 1 < B := by
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
    dsimp [B]; rw [one_lt_div hrr0]; linarith
  have hD1 : 1 < D := by dsimp [D]; nlinarith
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθ_eq : 1 - θ = (1 - τ) * ξ + τ * ξ ^ 2 := by
    dsimp [θ, D, B, ξ]
    have hrl : (r : ℝ) + (l : ℝ) ≠ 0 := by positivity
    field_simp [hrr0.ne', hrl]; ring
  have hθ1 : θ ≤ 1 := by nlinarith [sq_nonneg ξ]
  have h1mθ : (1 - τ) * ξ ≤ 1 - θ := by nlinarith [sq_nonneg ξ]
  have hα0 : 0 < α := by
    dsimp [α]
    have h1 : c * ξ ≤ 1 / 16 := by nlinarith
    have h2 : c * ξ / (r : ℝ) ^ 2 ≤ 1 / (16 * (r : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 : 1 / (16 * (r : ℝ) ^ 2) < 1 / (r : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hrr0]; nlinarith
    linarith
  have hα_le : α ≤ 1 / (r : ℝ) := by
    dsimp [α]; linarith [show 0 < c * ξ / (r : ℝ) ^ 2 by positivity]
  have hslope := logCosh_div_antitone hh0.le hα0 hα_le
  rw [show 1 / (r : ℝ) * h = q by dsimp [q]; ring,
    show logCosh q / (1 / (r : ℝ)) = (r : ℝ) * logCosh q by field_simp [hrr0.ne']] at hslope
  have hstep1 : (r : ℝ) * logCosh q - h ^ 2 * c * ξ / (2 * (r : ℝ) ^ 2) ≤
      logCosh (α * h) / α := by
    have : h ^ 2 / 2 * (1 / (r : ℝ) - α) = h ^ 2 * c * ξ / (2 * (r : ℝ) ^ 2) := by
      dsimp [α]; ring
    linarith
  let μ : ℝ := (2 : ℝ)⁻¹ ^ r
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hμ_sum : ∑ _σ : Fin r → Bool, μ = 1 := by simp [μ]
  have hμ_eq : ∀ σ : Fin r → Bool, ∏ i : Fin r, degSignProb 0 (σ i) = μ := fun _ => by
    simp [μ, degSignProb_zero]
  let Y : (Fin r → Bool) → ℝ := fun σ => logCosh (q * degSignSum σ)
  have hY0 : ∀ σ, 0 ≤ Y σ := fun σ => logCosh_nonneg _
  let Z : ℝ → ℝ := fun t => ∑ σ : Fin r → Bool, μ * Real.exp (t * Y σ)
  let Z' : ℝ → ℝ := fun t => ∑ σ : Fin r → Bool, μ * Y σ * Real.exp (t * Y σ)
  let Z'' : ℝ → ℝ := fun t => ∑ σ : Fin r → Bool, μ * Y σ ^ 2 * Real.exp (t * Y σ)
  have hZ_pos : ∀ t, 0 < Z t := fun t =>
    Finset.sum_pos (fun σ _ => mul_pos hμ_pos (Real.exp_pos _)) Finset.univ_nonempty
  have hZ1_d : ∀ t, HasDerivAt Z (Z' t) t := fun t => by
    apply HasDerivAt.fun_sum; intro σ _
    have he : HasDerivAt (fun s => Real.exp (s * Y σ)) (Real.exp (t * Y σ) * (1 * Y σ)) t :=
      ((hasDerivAt_id' t).mul_const (Y σ)).exp
    convert he.const_mul μ using 1; ring
  have hZ2_d : ∀ t, HasDerivAt Z' (Z'' t) t := fun t => by
    apply HasDerivAt.fun_sum; intro σ _
    have he : HasDerivAt (fun s => Real.exp (s * Y σ)) (Real.exp (t * Y σ) * (1 * Y σ)) t :=
      ((hasDerivAt_id' t).mul_const (Y σ)).exp
    convert he.const_mul (μ * Y σ) using 1; ring
  have hZ1 : Z 1 = Real.cosh q ^ r := by
    rw [← signExpect_zero_cosh r q]
    apply Finset.sum_congr rfl; intro σ _
    dsimp only [Y]; rw [hμ_eq, one_mul, logCosh, Real.exp_log (Real.cosh_pos _)]
  have hZ1_le : Z 1 ≤ Real.exp (h ^ 2 / (2 * (r : ℝ))) := by
    rw [← Real.exp_log (hZ_pos 1), hZ1, Real.log_pow]
    apply Real.exp_le_exp.mpr
    have hlc : Real.log (Real.cosh q) ≤ q ^ 2 / 2 := logCosh_le_half_sq q
    have hrq : (r : ℝ) * (q ^ 2 / 2) = h ^ 2 / (2 * (r : ℝ)) := by dsimp [q]; field_simp [hrr0.ne']
    linarith [mul_le_mul_of_nonneg_left hlc hrr0.le]
  have hZt_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, Z t ^ 2 ≤ Real.exp (h ^ 2 / (r : ℝ)) := fun t ht => by
    have hle : Z t ≤ Z 1 := Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2, hY0 σ])) hμ_pos.le
    calc
      Z t ^ 2 ≤ Z 1 ^ 2 := pow_le_pow_left₀ (hZ_pos t).le hle 2
      _ ≤ Real.exp (h ^ 2 / (2 * (r : ℝ))) ^ 2 := pow_le_pow_left₀ (hZ_pos 1).le hZ1_le 2
      _ = Real.exp (h ^ 2 / (r : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  let Ybar : ℝ := ∑ σ : Fin r → Bool, μ * Y σ
  let VarY : ℝ := ∑ σ : Fin r → Bool, μ * (Y σ - Ybar) ^ 2
  have hrq_eq : (r : ℝ) * q ^ 2 = h ^ 2 / (r : ℝ) := by dsimp [q]; field_simp [hrr0.ne']
  have h1mr : 0 ≤ 1 - 1 / (r : ℝ) := by rw [sub_nonneg, div_le_one hrr0]; linarith
  have h1mh : 0 ≤ 1 - h ^ 2 / (r : ℝ) := by rw [sub_nonneg, div_le_one hrr0]; nlinarith
  have hVar_ge2 : h ^ 4 / (2 * (r : ℝ) ^ 2) * (1 - 1 / (r : ℝ)) *
      (1 - h ^ 2 / (r : ℝ)) ^ 2 ≤ VarY := by
    have hv := logCosh_var_ge (by omega : 2 ≤ r) hq (by rw [hrq_eq]; linarith)
    dsimp only at hv
    have heq : (r : ℝ) * ((r : ℝ) - 1) / 2 * (q ^ 2 * (1 - (r : ℝ) * q ^ 2)) ^ 2 =
        h ^ 4 / (2 * (r : ℝ) ^ 2) * (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 2 := by
      rw [hrq_eq]; dsimp [q]; field_simp [hrr0.ne']
    rw [heq] at hv; exact hv
  have hvar2 : 2 * VarY = ∑ σ : Fin r → Bool, ∑ τ : Fin r → Bool, μ * μ * (Y σ - Y τ) ^ 2 := by
    have hsum_y2 : VarY = (∑ σ, μ * Y σ ^ 2) - Ybar ^ 2 := by
      have : ∑ σ : Fin r → Bool, μ * (Y σ - Ybar) ^ 2 =
          (∑ σ, μ * Y σ ^ 2) - 2 * Ybar * (∑ σ, μ * Y σ) + Ybar ^ 2 * (∑ _σ : Fin r → Bool, μ) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro σ _; ring
      dsimp [VarY]; rw [this, hμ_sum]; dsimp [Ybar]; ring
    have hrhs : ∑ σ : Fin r → Bool, ∑ τ : Fin r → Bool, μ * μ * (Y σ - Y τ) ^ 2 =
        (∑ σ : Fin r → Bool, μ * Y σ ^ 2) * (∑ _τ : Fin r → Bool, μ) + (∑ _σ : Fin r → Bool, μ) * (∑ τ : Fin r → Bool, μ * Y τ ^ 2) -
          2 * ((∑ σ, μ * Y σ) * (∑ τ, μ * Y τ)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro σ _; apply Finset.sum_congr rfl; intro τ _; ring
    rw [hsum_y2, hrhs, hμ_sum]; dsimp [Ybar]; ring
  let m₀ : ℝ := h ^ 4 / (2 * (r : ℝ) ^ 2) * (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3
  have hm₀_nn : 0 ≤ m₀ := by dsimp [m₀]; positivity
  have hJ''_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, m₀ ≤ (Z'' t * Z t - Z' t ^ 2) / Z t ^ 2 := by
    intro t ht
    have hnum_eq : 2 * (Z'' t * Z t - Z' t ^ 2) =
        ∑ σ : Fin r → Bool, ∑ τ : Fin r → Bool,
          μ * μ * Real.exp (t * (Y σ + Y τ)) * (Y σ - Y τ) ^ 2 := by
      have h1 : ∑ σ : Fin r → Bool, ∑ τ : Fin r → Bool,
          μ * μ * Real.exp (t * (Y σ + Y τ)) * (Y σ - Y τ) ^ 2 =
          Z'' t * Z t + Z t * Z'' t - 2 * (Z' t * Z' t) := by
        simp only [Z, Z', Z'', Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro σ _; apply Finset.sum_congr rfl; intro τ _
        rw [mul_add, Real.exp_add]; ring
      rw [h1, sq]; ring
    have hnum_ge : VarY ≤ Z'' t * Z t - Z' t ^ 2 := by
      have h2 : 2 * VarY ≤ 2 * (Z'' t * Z t - Z' t ^ 2) := by
        rw [hnum_eq, hvar2]
        apply Finset.sum_le_sum; intro σ _; apply Finset.sum_le_sum; intro τ _
        have hexp1 : 1 ≤ Real.exp (t * (Y σ + Y τ)) :=
          Real.one_le_exp (mul_nonneg ht.1 (add_nonneg (hY0 σ) (hY0 τ)))
        have hnn : 0 ≤ μ * μ * (Y σ - Y τ) ^ 2 := mul_nonneg (mul_nonneg hμ_pos.le hμ_pos.le) (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_left hexp1 hnn
        rw [show μ * μ * Real.exp (t * (Y σ + Y τ)) * (Y σ - Y τ) ^ 2 =
          μ * μ * (Y σ - Y τ) ^ 2 * Real.exp (t * (Y σ + Y τ)) by ring]
        linarith only [hm]
      linarith only [h2]
    rw [le_div_iff₀ (sq_pos_of_pos (hZ_pos t))]
    have hexp_le : (1 - h ^ 2 / (r : ℝ)) * Real.exp (h ^ 2 / (r : ℝ)) ≤ 1 := by
      have hinv : 1 - h ^ 2 / (r : ℝ) ≤ Real.exp (-(h ^ 2 / (r : ℝ))) := by
        linarith [Real.add_one_le_exp (-(h ^ 2 / (r : ℝ)))]
      calc
        _ ≤ Real.exp (-(h ^ 2 / (r : ℝ))) * Real.exp (h ^ 2 / (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      m₀ * Z t ^ 2 ≤ m₀ * Real.exp (h ^ 2 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (hZt_sq t ht) hm₀_nn
      _ = (h ^ 4 / (2 * (r : ℝ) ^ 2) * (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 2) *
          ((1 - h ^ 2 / (r : ℝ)) * Real.exp (h ^ 2 / (r : ℝ))) := by dsimp [m₀]; ring
      _ ≤ VarY * 1 := mul_le_mul hVar_ge2 hexp_le (mul_nonneg h1mh (Real.exp_pos _).le)
          (le_trans (by positivity) hVar_ge2)
      _ ≤ Z'' t * Z t - Z' t ^ 2 := by linarith
  have hgap := convex_cgf_gap (J := fun t => Real.log (Z t)) (J' := fun t => Z' t / Z t)
    (J'' := fun t => (Z'' t * Z t - Z' t ^ 2) / Z t ^ 2)
    hθ0 hθ1 (by simp [Z, hμ_sum])
    (fun t => (hZ1_d t).log (hZ_pos t).ne')
    (fun t => by convert (hZ2_d t).fun_div (hZ1_d t) (hZ_pos t).ne' using 1; rw [sq]) hJ''_ge
  have hJ1 : Real.log (Z 1) = (r : ℝ) * logCosh q := by simp [hZ1, Real.log_pow, logCosh]
  have hJθ : Real.log (Z θ) / θ = freeF r q θ 0 0 := by
    rw [freeF, div_eq_inv_mul]; congr 2
    apply Finset.sum_congr rfl; intro σ _
    dsimp only [Y]; rw [hμ_eq, add_zero, coshPow_eq_exp]
  rw [hJ1, hJθ] at hgap
  have hcomb : (1 - τ) * ξ * m₀ / 2 ≤ (r : ℝ) * logCosh q - freeF r q θ 0 0 := by
    have := mul_le_mul_of_nonneg_right h1mθ hm₀_nn; linarith
  have halg : h ^ 2 * ξ / (2 * (r : ℝ) ^ 2) *
      ((1 - τ) * (h ^ 2 / 2) * (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3 - c) =
      (1 - τ) * ξ * m₀ / 2 - h ^ 2 * c * ξ / (2 * (r : ℝ) ^ 2) := by dsimp [m₀]; ring
  linarith

/-- Uniform `(BB4)` strict gap for `c = 1/16`, `τ = 1/1000`, `δ = 10⁻⁶`, all `r ≥ 2`. -/
private lemma freeF_bb4_uniform {r l : ℕ} (hr : 2 ≤ r) (hl1 : 1 ≤ l) (hlr : l ≤ r) :
    let ξ : ℝ := (l : ℝ) / ((r : ℝ) + (l : ℝ))
    let B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
    let τ : ℝ := 1 / 1000
    let c : ℝ := 1 / 16
    let δ : ℝ := 1 / 10 ^ 6
    let D : ℝ := 1 + τ * ξ
    let θ : ℝ := D / B
    let α : ℝ := 1 / (r : ℝ) - c * ξ / (r : ℝ) ^ 2
    let h : ℝ := if r = 2 then 11 / 20 else 1 / 2 - τ
    freeF r (h / (r : ℝ)) θ 0 0 + 10 * δ * ξ / (r : ℝ) ^ 2 ≤ logCosh (α * h) / α := by
  intro ξ B τ c δ D θ α h
  have hξ0 : 0 < ξ := by dsimp [ξ]; positivity
  by_cases hr2 : r = 2
  · subst hr2
    have hξ1 : ξ ≤ 1 / 2 := by
      have : (l : ℝ) ≤ 2 := by exact_mod_cast hlr
      dsimp [ξ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hB1 : 1 < B := by
      have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
      dsimp [B]; rw [one_lt_div (by norm_num)]; linarith
    have hD1 : 1 < D := by dsimp [D, τ]; nlinarith
    have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
    have hθ_eq : 1 - θ = (1 - τ) * ξ + τ * ξ ^ 2 := by
      dsimp [θ, D, B, ξ, τ]
      have hrl : (2 : ℝ) + (l : ℝ) ≠ 0 := by positivity
      norm_num; field_simp [hrl]; ring
    have hθ1 : θ ≤ 1 := by
      have : (0 : ℝ) ≤ (999 / 1000) * ξ + (1 / 1000) * ξ ^ 2 :=
        add_nonneg (by linarith only [hξ0]) (mul_nonneg (by norm_num) (sq_nonneg ξ))
      dsimp only [τ] at hθ_eq; linarith only [hθ_eq, this]
    have h1mθ : (1 - τ) * ξ ≤ 1 - θ := by
      have : (0 : ℝ) ≤ (1 / 1000) * ξ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg ξ)
      dsimp only [τ] at hθ_eq ⊢; linarith only [hθ_eq, this]
    have hh_eq : h = 11 / 20 := by simp [h]
    have hα0 : 0 < α := by
      have : α = 1 / 2 - (1 / 16) * ξ / 4 := by dsimp [α, c]; norm_num
      linarith
    have hα_le : α ≤ 1 / 2 := by
      have : α = 1 / 2 - (1 / 16) * ξ / 4 := by dsimp [α, c]; norm_num
      linarith
    have hslope := logCosh_div_antitone (show (0 : ℝ) ≤ 11 / 20 by norm_num) hα0 hα_le
    have hstep1 : 2 * logCosh (11 / 40) - (11 / 20) ^ 2 * c * ξ / 8 ≤ logCosh (α * h) / α := by
      rw [hh_eq]
      rw [show (1 / 2 : ℝ) * (11 / 20) = 11 / 40 by norm_num] at hslope
      have : (11 / 20 : ℝ) ^ 2 / 2 * (1 / 2 - α) = (11 / 20 : ℝ) ^ 2 * c * ξ / 8 := by
        dsimp [α]; norm_num; ring
      linarith
    set b₀ : ℝ := logCosh (11 / 20)
    have hb₀_lo : (11 / 20 : ℝ) ^ 2 / 2 - (11 / 20 : ℝ) ^ 4 / 12 ≤ b₀ := logCosh_ge_taylor _
    have hb₀_hi : b₀ ≤ (11 / 20 : ℝ) ^ 2 / 2 := logCosh_le_half_sq _
    let J : ℝ → ℝ := fun t => Real.log ((1 + Real.exp (t * b₀)) / 2)
    let J' : ℝ → ℝ := fun t => b₀ * Real.exp (t * b₀) / (1 + Real.exp (t * b₀))
    let J'' : ℝ → ℝ := fun t => b₀ ^ 2 * Real.exp (t * b₀) / (1 + Real.exp (t * b₀)) ^ 2
    have hden : ∀ t, 0 < (1 + Real.exp (t * b₀)) / 2 := fun t => by positivity
    have hd1 : ∀ t, HasDerivAt J (J' t) t := fun t => by
      have he : HasDerivAt (fun s => Real.exp (s * b₀)) (Real.exp (t * b₀) * (1 * b₀)) t :=
        ((hasDerivAt_id' t).mul_const b₀).exp
      have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_add he).div_const 2
      have h2 := h1.log (hden t).ne'
      convert h2 using 1; dsimp [J']; field_simp; ring
    have hd2 : ∀ t, HasDerivAt J' (J'' t) t := fun t => by
      have he : HasDerivAt (fun s => Real.exp (s * b₀)) (Real.exp (t * b₀) * (1 * b₀)) t :=
        ((hasDerivAt_id' t).mul_const b₀).exp
      have h1 := (he.const_mul b₀).fun_div ((hasDerivAt_const t (1 : ℝ)).fun_add he) (by positivity)
      convert h1 using 1; dsimp [J'']; ring
    have hJ0 : J 0 = 0 := by simp [J]
    have hJ1 : J 1 = 2 * logCosh (11 / 40) := by
      rw [show (2 : ℝ) * logCosh (11 / 40) = Real.log (Real.cosh (11 / 40) ^ 2) by
        rw [Real.log_pow]; norm_num; rfl]
      dsimp [J]; congr 1
      rw [one_mul, show Real.exp b₀ = Real.cosh (11 / 20) from
        Real.exp_log (Real.cosh_pos _), Real.cosh_eq, Real.cosh_eq, sq]
      have he1 : Real.exp (11 / 20) = Real.exp (11 / 40) * Real.exp (11 / 40) := by
        rw [← Real.exp_add]; norm_num
      have he2 : Real.exp (-(11 / 20)) = Real.exp (-(11 / 40)) * Real.exp (-(11 / 40)) := by
        rw [← Real.exp_add]; norm_num
      have he3 : Real.exp (11 / 40) * Real.exp (-(11 / 40)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [he1, he2]; linarith
    have hJθ : J θ / θ = freeF 2 (h / 2) θ 0 0 := by
      rw [freeF, div_eq_inv_mul, hh_eq]; dsimp [J, polyP, signExpect]; congr 2
      let e : Bool × Bool ≃ (Fin 2 → Bool) :=
        (Equiv.prodCongr (Equiv.refl Bool) (Equiv.funUnique (Fin 1) Bool).symm).trans
          (Fin.consEquiv (fun _ : Fin 2 => Bool))
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, e, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
        Prod.map_apply, Equiv.funUnique_symm_apply, uniqueElim_default, Fin.consEquiv_apply,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_zero, degSignProb_zero,
        degSignSum, Fin.sum_univ_succ, Fin.sum_univ_zero, degSign,
        ite_true, Bool.false_eq_true, ite_false, add_zero, mul_one,
        show (0 : Fin 1) = default from rfl]
      rw [show (11 / 20 : ℝ) / 2 * (1 + 1) = 11 / 20 by norm_num,
        show (11 / 20 : ℝ) / 2 * (1 + -1) = 0 by norm_num,
        show (11 / 20 : ℝ) / 2 * (-1 + 1) = 0 by norm_num,
        show (11 / 20 : ℝ) / 2 * (-1 + -1) = -(11 / 20) by norm_num,
        coshPow_neg, coshPow_eq_exp, coshPow_eq_exp, logCosh_zero, mul_zero, Real.exp_zero]
      ring
    let m₀ : ℝ := b₀ ^ 2 / 4 * (1 - b₀ ^ 2 / 4)
    have hJ''_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, m₀ ≤ J'' t := by
      intro t ht
      have hsech : Real.exp (t * b₀) / (1 + Real.exp (t * b₀)) ^ 2 =
          (1 - Real.tanh (t * b₀ / 2) ^ 2) / 4 := by
        rw [one_sub_tanh_sq, Real.cosh_eq]
        set u := t * b₀ / 2
        rw [show t * b₀ = u + u by ring, Real.exp_add, Real.exp_neg]
        have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
        field_simp [he]; ring
      dsimp [J'', m₀]; rw [mul_div_assoc, hsech]
      have hts : Real.tanh (t * b₀ / 2) ^ 2 ≤ b₀ ^ 2 / 4 := by
        calc
          Real.tanh (t * b₀ / 2) ^ 2 ≤ (t * b₀ / 2) ^ 2 := tanh_sq_le_sq _
          _ = t ^ 2 * (b₀ ^ 2 / 4) := by ring
          _ ≤ 1 * (b₀ ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2]) (by positivity)
          _ = b₀ ^ 2 / 4 := one_mul _
      nlinarith [sq_nonneg b₀]
    have hgap := convex_cgf_gap hθ0 hθ1 hJ0 hd1 hd2 hJ''_ge
    rw [hJ1, hJθ] at hgap
    have hm₀_lb : (143 / 1000 : ℝ) ^ 2 / 4 * (99 / 100) ≤ m₀ := by
      have h1 : (143 / 1000 : ℝ) ^ 2 ≤ b₀ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num at hb₀_lo; linarith) 2
      have h2 : b₀ ^ 2 ≤ (16 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by norm_num at hb₀_lo; linarith) (by norm_num at hb₀_hi; linarith) 2
      dsimp [m₀]
      exact mul_le_mul (by linarith) (by norm_num at h2; linarith) (by norm_num) (by positivity)
    have h1mθ' : (999 / 1000 : ℝ) * ξ ≤ 1 - θ := by dsimp [τ] at h1mθ; linarith
    have hm1 : (999 / 1000 : ℝ) * ξ * ((143 / 1000 : ℝ) ^ 2 / 4 * (99 / 100)) ≤ (1 - θ) * m₀ :=
      mul_le_mul h1mθ' hm₀_lb (by positivity) (by linarith [hξ0])
    have hst : (2 : ℝ) * logCosh (11 / 40) - (11 / 20) ^ 2 * (1 / 16) * ξ / 8 ≤
        logCosh (α * h) / α := hstep1
    have hdl : 10 * δ * ξ / ((2 : ℕ) : ℝ) ^ 2 = (10 * (1 / 10 ^ 6) / 4) * ξ := by
      dsimp [δ]; norm_num; ring
    rw [hdl]; norm_num at hm1 hst hgap ⊢; linarith
  · have hr3 : 3 ≤ r := by omega
    have hrr : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
    have hh_eq : h = 499 / 1000 := by simp [h, hr2, τ]; norm_num
    have hbb4 := freeF_bb4_ge_three hr3 hl1 hlr (c := c) (τ := τ) (h := h)
      (by norm_num [τ]) (by norm_num [τ]) (by norm_num [c]) (by norm_num [c])
      (by rw [hh_eq]; norm_num) (by rw [hh_eq]; norm_num)
    have hr1 : (2 / 3 : ℝ) ≤ 1 - 1 / (r : ℝ) := by
      have : 1 / (r : ℝ) ≤ 1 / 3 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hrr
      linarith
    have hr2' : (11 / 12 : ℝ) ≤ 1 - h ^ 2 / (r : ℝ) := by
      rw [hh_eq]
      have : (499 / 1000 : ℝ) ^ 2 / (r : ℝ) ≤ (1 / 4) / 3 :=
        div_le_div₀ (by norm_num) (by norm_num) (by norm_num) hrr
      linarith
    have hr3' : (11 / 12 : ℝ) ^ 3 ≤ (1 - h ^ 2 / (r : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hr2' 3
    have hbr : (1 / 1000 : ℝ) ≤
        (1 - τ) * (h ^ 2 / 2) * (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3 - c := by
      have hprod : (2 / 3 : ℝ) * (11 / 12) ^ 3 ≤
          (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3 :=
        mul_le_mul hr1 hr3' (by norm_num) (by linarith)
      rw [hh_eq]; rw [hh_eq] at hprod; dsimp [τ, c]; norm_num at hprod ⊢; linarith
    have hξr : 0 ≤ ξ / (r : ℝ) ^ 2 := by positivity
    change h ^ 2 * ξ / (2 * (r : ℝ) ^ 2) *
        ((1 - τ) * (h ^ 2 / 2) * (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3 - c) ≤
      logCosh (α * h) / α - freeF r (h / (r : ℝ)) θ 0 0 at hbb4
    have hm1 := mul_le_mul_of_nonneg_left hbr (show 0 ≤ h ^ 2 * ξ / (2 * (r : ℝ) ^ 2) by positivity)
    have hstep : 10 * δ ≤ h ^ 2 / 2 * (1 / 1000) := by rw [hh_eq]; norm_num [δ]
    have hm2 := mul_le_mul_of_nonneg_right hstep hξr
    linarith [show 10 * δ * ξ / (r : ℝ) ^ 2 = 10 * δ * (ξ / (r : ℝ) ^ 2) by ring,
      show h ^ 2 * ξ / (2 * (r : ℝ) ^ 2) * (1 / 1000) = h ^ 2 / 2 * (1 / 1000) * (ξ / (r : ℝ) ^ 2) by ring]

/-- Asymptotic `(BB4)` strict gap for `c = (1 - ε) / 8`, `0 < ε < 1`. -/
private lemma freeF_bb4_asymptotic {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (τ δ : ℝ) (r₀ : ℕ),
      0 < τ ∧ τ ≤ 1 / 1000 ∧ 0 < δ ∧ δ ≤ 1 / 10 ^ 6 ∧ 3 ≤ r₀ ∧
      ∀ (r l : ℕ), r₀ ≤ r → 1 ≤ l → l ≤ r →
        let ξ : ℝ := (l : ℝ) / ((r : ℝ) + (l : ℝ))
        let B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
        let D : ℝ := 1 + τ * ξ
        let θ : ℝ := D / B
        let c : ℝ := (1 - ε) / 8
        let α : ℝ := 1 / (r : ℝ) - c * ξ / (r : ℝ) ^ 2
        let h : ℝ := if r = 2 then 11 / 20 else 1 / 2 - τ
        freeF r (h / (r : ℝ)) θ 0 0 + 10 * δ * ξ / (r : ℝ) ^ 2 ≤ logCosh (α * h) / α := by
  let τ : ℝ := min (1 / 1000) (ε / 100)
  let δ : ℝ := min (1 / 10 ^ 6) (ε / 2000)
  let r₀ : ℕ := max 3 (Nat.ceil (100 / ε) + 1)
  have hτ0 : 0 < τ := lt_min (by norm_num) (by linarith)
  have hτ1 : τ ≤ 1 / 1000 := min_le_left _ _
  have hτε : τ ≤ ε / 100 := min_le_right _ _
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 10 ^ 6 := min_le_left _ _
  have hδε : δ ≤ ε / 2000 := min_le_right _ _
  refine ⟨τ, δ, r₀, hτ0, hτ1, hδ0, hδ1, le_max_left _ _, fun r l hr hl1 hlr => ?_⟩
  intro ξ B D θ c α h
  have hr3 : 3 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : r ≠ 2 := by omega
  have hh_eq : h = 1 / 2 - τ := by simp [h, hr2]
  have hh0 : 0 < h := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hbb4 := freeF_bb4_ge_three hr3 hl1 hlr (c := c) (τ := τ) (h := h)
    hτ0 hτ1 (by dsimp [c]; linarith) (by dsimp [c]; linarith) hh0 hh1
  have hr_big : 100 / ε ≤ (r : ℝ) := by
    have h1 : Nat.ceil (100 / ε) + 1 ≤ r := le_trans (le_max_right _ _) hr
    have h2 : 100 / ε ≤ (Nat.ceil (100 / ε) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (100 / ε) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith
  have hrr : (0 : ℝ) < (r : ℝ) := by positivity
  have hinv_r : 1 / (r : ℝ) ≤ ε / 100 := by
    rw [div_le_div_iff₀ hrr (by norm_num)]
    linarith [(div_le_iff₀ hε0).mp hr_big]
  have ht1 : (1 / 8) * (1 - ε / 10) ≤ (1 - τ) * (h ^ 2 / 2) := by
    rw [hh_eq]
    have h1 : 1 - ε / 100 ≤ 1 - τ := by linarith
    have h2 : (1 / 2) * (1 - ε / 50) ≤ 1 / 2 - τ := by linarith
    have h3 : ((1 / 2) * (1 - ε / 50)) ^ 2 ≤ (1 / 2 - τ) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) h2 2
    have h4 : 1 - ε / 10 ≤ (1 - ε / 100) * (1 - ε / 50) ^ 2 := by nlinarith [sq_nonneg ε]
    have h5 : (1 - ε / 100) * (((1 / 2) * (1 - ε / 50)) ^ 2 / 2) ≤
        (1 - τ) * ((1 / 2 - τ) ^ 2 / 2) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    linarith
  have hr_prod : 1 - ε / 10 ≤ (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3 := by
    have h1 : 1 - ε / 100 ≤ 1 - 1 / (r : ℝ) := by linarith
    have h2 : h ^ 2 / (r : ℝ) ≤ 1 / (r : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hrr.le
    have h3 : (1 - ε / 100) ^ 3 ≤ (1 - h ^ 2 / (r : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 3
    have h4 := mul_le_mul h1 h3 (pow_nonneg (by linarith) 3) (by linarith)
    have ha : 1 - ε / 50 ≤ (1 - ε / 100) ^ 2 := by nlinarith [sq_nonneg ε]
    have hb : (1 - ε / 50) ^ 2 ≤ ((1 - ε / 100) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) ha 2
    have hc : 1 - ε / 10 ≤ (1 - ε / 50) ^ 2 := by nlinarith [sq_nonneg ε]
    linarith
  have hbr : ε / 20 ≤
      (1 - τ) * (h ^ 2 / 2) * (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3 - c := by
    have hmul : (1 / 8) * (1 - ε / 10) * (1 - ε / 10) ≤
        (1 - τ) * (h ^ 2 / 2) * ((1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3) :=
      mul_le_mul ht1 hr_prod (by linarith) (mul_nonneg (by linarith) (by positivity))
    dsimp [c]; nlinarith [sq_nonneg ε]
  have hξr : 0 ≤ ξ / (r : ℝ) ^ 2 := by dsimp [ξ]; positivity
  change h ^ 2 * ξ / (2 * (r : ℝ) ^ 2) *
      ((1 - τ) * (h ^ 2 / 2) * (1 - 1 / (r : ℝ)) * (1 - h ^ 2 / (r : ℝ)) ^ 3 - c) ≤
    logCosh (α * h) / α - freeF r (h / (r : ℝ)) θ 0 0 at hbb4
  have hh_sq : (1 / 5 : ℝ) ≤ h ^ 2 := by
    have : (49 / 100 : ℝ) ≤ h := by linarith only [hh_eq, hτ1]
    have := pow_le_pow_left₀ (by norm_num) this 2
    norm_num at this; linarith only [this]
  have hstep : 10 * δ ≤ h ^ 2 / 2 * (ε / 20) := by
    have hm := mul_le_mul_of_nonneg_right hh_sq (show 0 ≤ ε / 20 by linarith only [hε0])
    linarith only [hδε, hm]
  have hm1 := mul_le_mul_of_nonneg_left hbr (show 0 ≤ h ^ 2 * ξ / (2 * (r : ℝ) ^ 2) by positivity)
  have hm2 := mul_le_mul_of_nonneg_right hstep hξr
  linarith [show 10 * δ * ξ / (r : ℝ) ^ 2 = 10 * δ * (ξ / (r : ℝ) ^ 2) by ring,
    show h ^ 2 * ξ / (2 * (r : ℝ) ^ 2) * (ε / 20) = h ^ 2 / 2 * (ε / 20) * (ξ / (r : ℝ) ^ 2) by ring]

/-- Binary relative entropy `I(z) = ((1 + z) log(1 + z) + (1 - z) log(1 - z)) / 2`. -/
private def binRate (z : ℝ) : ℝ :=
  ((1 + z) * Real.log (1 + z) + (1 - z) * Real.log (1 - z)) / 2

private lemma binRate_tanh (t : ℝ) : binRate (Real.tanh t) = t * Real.tanh t - logCosh t := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have he : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
  have hp : Real.log (1 + Real.tanh t) = t - Real.log (Real.cosh t) := by
    rw [show 1 + Real.tanh t = Real.exp t / Real.cosh t by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]; field_simp [he]; ring,
      Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_exp]
  have hm : Real.log (1 - Real.tanh t) = -t - Real.log (Real.cosh t) := by
    rw [show 1 - Real.tanh t = Real.exp (-t) / Real.cosh t by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]; field_simp [he]; ring,
      Real.log_div (Real.exp_pos _).ne' hc.ne', Real.log_exp]
  dsimp [binRate, logCosh]; rw [hp, hm]; ring

private lemma binRate_tanh_pos {t : ℝ} (ht : 0 < t) : 0 < binRate (Real.tanh t) := by
  rw [binRate_tanh]
  have h := strictMonoOn_of_deriv_pos (f := fun s => s * Real.tanh s - logCosh s) (convex_Ici 0)
    (fun s _ => (((hasDerivAt_id' s).fun_mul (hasDerivAt_tanh' s)).fun_sub
      (hasDerivAt_logCosh s)).continuousAt.continuousWithinAt)
    (fun s hs => by
      rw [interior_Ici, Set.mem_Ioi] at hs
      have hd : HasDerivAt (fun y => y * Real.tanh y - logCosh y) (s * (1 - Real.tanh s ^ 2)) s := by
        convert ((hasDerivAt_id' s).fun_mul (hasDerivAt_tanh' s)).fun_sub
          (hasDerivAt_logCosh s) using 1; ring
      rw [hd.deriv]; exact mul_pos hs (by linarith [tanh_sq_lt_one s]))
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht
  simpa [logCosh_zero] using h

/-- Lipschitz upper bound on `binRate` on `[z, (1 + z) / 2]` for `0 ≤ z < 1`. -/
private lemma binRate_sub_le {z z' : ℝ} (hz0 : 0 ≤ z) (hzz' : z ≤ z')
    (hz'1 : z' ≤ (1 + z) / 2) (hz1 : z < 1) :
    binRate z' - binRate z ≤ Real.log (4 / (1 - z)) * (z' - z) := by
  have h := le_of_hasDerivAt_Icc (g := fun t => Real.log (4 / (1 - z)) * t - binRate t)
    (g' := fun t => Real.log (4 / (1 - z)) - Real.log ((1 + t) / (1 - t)) / 2) hzz'
    (fun t ht => by
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have ha := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).fun_mul
        (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log h1.ne')
      have hb := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_mul
        (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log h2.ne')
      dsimp only [binRate]
      convert ((hasDerivAt_id' t).const_mul (Real.log (4 / (1 - z)))).fun_sub
        ((ha.fun_add hb).div_const 2) using 1
      rw [Real.log_div h1.ne' h2.ne']; field_simp [h1.ne', h2.ne']; ring)
    (fun t ht => by
      have h1 : 0 < 1 + t := by linarith [ht.1]
      have h2 : 0 < 1 - t := by linarith [ht.2]
      have hle : (1 + t) / (1 - t) ≤ 4 / (1 - z) := by
        rw [div_le_div_iff₀ h2 (by linarith)]; nlinarith [ht.1, ht.2]
      have hlog := Real.log_le_log (div_pos h1 h2) hle
      have hlog0 : 0 ≤ Real.log (4 / (1 - z)) :=
        Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith)
      linarith)
  linarith

end ScalarLogCosh


/-! ### Part 2: Entropy, empirical laws, and randomly thinned Hamming host (§4.2) -/

section HammingHost

/-- Natural-logarithm Shannon entropy of a finite distribution (with `0 * log 0 = 0`). -/
private def shannonEntropy {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  -∑ x : α, μ x * Real.log (μ x)

private lemma shannonEntropy_congr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (μ : α → ℝ) :
    shannonEntropy (fun b => μ (e.symm b)) = shannonEntropy μ := by
  dsimp [shannonEntropy]
  congr 1
  exact Equiv.sum_comp e.symm (fun x => μ x * Real.log (μ x))

/-- Empirical distribution of a length-`m` sample. -/
private def empLaw {m : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin m → α) (x : α) : ℝ :=
  ((Finset.univ.filter fun c : Fin m => f c = x).card : ℝ) / (m : ℝ)

private lemma empLaw_nonneg {m : ℕ} {α : Type*} [DecidableEq α] (f : Fin m → α) (x : α) :
    0 ≤ empLaw f x := by
  dsimp [empLaw]; positivity

private lemma empLaw_isProbDist {m : ℕ} (hm : 1 ≤ m) {α : Type*} [Fintype α] [DecidableEq α]
    (f : Fin m → α) : IsProbDist (empLaw f) := by
  refine ⟨empLaw_nonneg f, ?_⟩
  dsimp [empLaw]
  rw [← Finset.sum_div, ← Nat.cast_sum,
    ← Finset.card_eq_sum_card_fiberwise (f := f) (t := (Finset.univ : Finset α))
      (fun c _ => Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  exact div_self (by positivity)

private lemma sum_empLaw_mul {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (f : Fin m → α) (g : α → ℝ) :
    ∑ x : α, empLaw f x * g x = ((m : ℝ)⁻¹) * ∑ c : Fin m, g (f c) := by
  dsimp [empLaw]
  rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset α))
    (g := f) (fun c _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_congr rfl (fun c hc => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [hc]), Finset.sum_const, nsmul_eq_mul]
  ring

private lemma empLaw_comp {m : ℕ} {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : Fin m → α) (g : α → β) (y : β) :
    empLaw (g ∘ f) y = ∑ x ∈ Finset.univ.filter (fun x : α => g x = y), empLaw f x := by
  dsimp [empLaw]
  rw [← Finset.sum_div, ← Nat.cast_sum]
  congr 1; norm_cast
  rw [Finset.card_eq_sum_card_fiberwise (f := f)
    (t := Finset.univ.filter (fun x : α => g x = y)) (by
      intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)]
  apply Finset.sum_congr rfl; intro x hx
  have hgx : g x = y := (Finset.mem_filter.mp hx).2
  congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨by rw [h, hgx], h⟩⟩

/-- Gibbs/KL variational lower bound relative to the uniform distribution on `α`. -/
private lemma gibbs_kl_le {α : Type*} [Fintype α] [Nonempty α]
    {μ : α → ℝ} (hμ : IsProbDist μ) (W : α → ℝ) :
    ∑ x : α, μ x * W x - (Real.log (Fintype.card α : ℝ) - shannonEntropy μ) ≤
      Real.log ((Fintype.card α : ℝ)⁻¹ * ∑ x : α, Real.exp (W x)) := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set U : ℝ := (Fintype.card α : ℝ)⁻¹
  have hU : 0 < U := inv_pos.mpr hcard
  set Z : ℝ := ∑ x : α, U * Real.exp (W x)
  have hZ : 0 < Z :=
    Finset.sum_pos (fun x _ => mul_pos hU (Real.exp_pos _)) Finset.univ_nonempty
  set S : Finset α := Finset.univ.filter fun x => 0 < μ x
  have hsum_S : ∀ F : α → ℝ, ∑ x : α, μ x * F x = ∑ x ∈ S, μ x * F x := fun F => by
    symm; apply Finset.sum_subset (Finset.subset_univ _); intro x _ hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
    rw [le_antisymm hx (hμ.1 x), zero_mul]
  have hpt : ∀ x ∈ S, μ x * (Real.log U + W x - Real.log (μ x) - Real.log Z) ≤
      U * Real.exp (W x) / Z - μ x := by
    intro x hx
    have hμx : 0 < μ x := (Finset.mem_filter.mp hx).2
    have harg : 0 < U * Real.exp (W x) / (μ x * Z) := by positivity
    have hle := Real.log_le_sub_one_of_pos harg
    rw [Real.log_div (mul_pos hU (Real.exp_pos _)).ne' (mul_pos hμx hZ).ne',
      Real.log_mul hU.ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hμx.ne' hZ.ne'] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hμx.le
    have hrhs : μ x * (U * Real.exp (W x) / (μ x * Z) - 1) = U * Real.exp (W x) / Z - μ x := by
      field_simp [hμx.ne', hZ.ne']
    linarith
  have htot := Finset.sum_le_sum hpt
  have hrhs_le : ∑ x ∈ S, (U * Real.exp (W x) / Z - μ x) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
    have h1 : ∑ x ∈ S, U * Real.exp (W x) ≤ Z :=
      Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg hU.le (Real.exp_pos _).le
    have h2 : ∑ x ∈ S, μ x = 1 := by
      have := hsum_S (fun _ => (1 : ℝ)); simpa [hμ.2] using this.symm
    rw [h2, sub_nonpos, div_le_one hZ]; exact h1
  have hlhs_eq : ∑ x ∈ S, μ x * (Real.log U + W x - Real.log (μ x) - Real.log Z) =
      Real.log U * (∑ x : α, μ x) + (∑ x : α, μ x * W x) + shannonEntropy μ -
        Real.log Z * (∑ x : α, μ x) := by
    rw [← hsum_S]
    dsimp only [shannonEntropy]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hlhs_eq, hμ.2, mul_one, mul_one] at htot
  have hlogU : Real.log U = -Real.log (Fintype.card α : ℝ) := Real.log_inv _
  have hZeq : Z = U * ∑ x : α, Real.exp (W x) := (Finset.mul_sum _ _ _).symm
  rw [← hZeq]
  linarith

/-- Chain rule for Shannon entropy on a product type. -/
private lemma shannonEntropy_chain {α β : Type*} [Fintype α] [Fintype β]
    {P : α × β → ℝ} (hP : IsProbDist P) :
    let PA : α → ℝ := fun a => ∑ b : β, P (a, b)
    ∑ a : α, PA a * shannonEntropy (fun b => P (a, b) / PA a) =
      shannonEntropy P - shannonEntropy PA := by
  intro PA
  have hterm : ∀ a : α, PA a * shannonEntropy (fun b => P (a, b) / PA a) =
      -(∑ b : β, P (a, b) * Real.log (P (a, b))) + PA a * Real.log (PA a) := by
    intro a
    have hPA0 : 0 ≤ PA a := Finset.sum_nonneg fun b _ => hP.1 (a, b)
    rcases eq_or_lt_of_le hPA0 with hPAz | hPAp
    · have hz : ∀ b : β, P (a, b) = 0 := fun b =>
        (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hP.1 (a, b')).mp hPAz.symm b (Finset.mem_univ b)
      simp [← hPAz, hz]
    · dsimp [shannonEntropy]
      rw [mul_neg, Finset.mul_sum]
      have hin : ∀ b : β, PA a * (P (a, b) / PA a * Real.log (P (a, b) / PA a)) =
          P (a, b) * Real.log (P (a, b)) - P (a, b) * Real.log (PA a) := by
        intro b
        rcases eq_or_lt_of_le (hP.1 (a, b)) with hbz | hbp
        · simp [← hbz]
        · rw [Real.log_div hbp.ne' hPAp.ne']
          field_simp [hPAp.ne']
      simp_rw [hin, Finset.sum_sub_distrib, ← Finset.sum_mul]
      dsimp [PA]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  dsimp [shannonEntropy]
  rw [Fintype.sum_prod_type]; ring

/-- Number of length-`m` arrays of a prescribed empirical count `q` is at most `exp(m * H(q/m))`. -/
private lemma card_arrays_of_type_le {m : ℕ} (hm : 1 ≤ m) {Γ : Type*} [Fintype Γ] [DecidableEq Γ]
    (q : Γ → Fin (m + 1)) (hq : ∑ x : Γ, (q x).val = m) :
    ((Finset.univ.filter fun arr : Fin m → Γ =>
        ∀ x : Γ, (Finset.univ.filter fun c : Fin m => arr c = x).card = (q x).val).card : ℝ) ≤
      Real.exp ((m : ℝ) * shannonEntropy (fun x : Γ => ((q x).val : ℝ) / (m : ℝ))) := by
  have hmr : (0 : ℝ) < (m : ℝ) := by positivity
  let μ : Γ → ℝ := fun x => ((q x).val : ℝ) / (m : ℝ)
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => by dsimp [μ]; positivity
  have hμ1 : ∑ x : Γ, μ x = 1 := by
    dsimp [μ]; rw [← Finset.sum_div, ← Nat.cast_sum, hq, div_self hmr.ne']
  set S := Finset.univ.filter fun arr : Fin m → Γ =>
    ∀ x : Γ, (Finset.univ.filter fun c : Fin m => arr c = x).card = (q x).val
  have hprod_eq : ∀ arr ∈ S, ∏ c : Fin m, μ (arr c) = ∏ x : Γ, μ x ^ (q x).val := by
    intro arr harr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at harr
    rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := (Finset.univ : Finset Γ))
      (g := arr) (fun _ _ => Finset.mem_univ _)]
    apply Finset.prod_congr rfl; intro x _
    rw [Finset.prod_congr rfl (fun c hc => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc; rw [hc]),
      Finset.prod_const, harr x]
  have hsum_le : (S.card : ℝ) * ∏ x : Γ, μ x ^ (q x).val ≤ 1 := by
    calc
      (S.card : ℝ) * ∏ x : Γ, μ x ^ (q x).val = ∑ _arr ∈ S, ∏ x : Γ, μ x ^ (q x).val := by
        simp
      _ = ∑ arr ∈ S, ∏ c : Fin m, μ (arr c) :=
        Finset.sum_congr rfl fun arr harr => (hprod_eq arr harr).symm
      _ ≤ ∑ arr : Fin m → Γ, ∏ c : Fin m, μ (arr c) :=
        Finset.sum_le_univ_sum_of_nonneg fun arr => Finset.prod_nonneg fun c _ => hμ0 _
      _ = (∑ x : Γ, μ x) ^ m := by
        rw [← Fintype.prod_sum (fun (_ : Fin m) (x : Γ) => μ x), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
      _ = 1 := by rw [hμ1, one_pow]
  have hinv : Real.exp ((m : ℝ) * shannonEntropy μ) * ∏ x : Γ, μ x ^ (q x).val = 1 := by
    dsimp [shannonEntropy]
    rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one; intro x _
    rcases Nat.eq_zero_or_pos (q x).val with hxz | hxp
    · simp [μ, hxz]
    · have hμp : 0 < μ x := div_pos (Nat.cast_pos.mpr hxp) hmr
      have harg : -((m : ℝ) * (μ x * Real.log (μ x))) = -(((q x).val : ℝ) * Real.log (μ x)) := by
        dsimp [μ]; field_simp [hmr.ne']
      rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hμp, inv_mul_cancel₀ (pow_pos hμp _).ne']
  calc
    (S.card : ℝ) = ((S.card : ℝ) * ∏ x : Γ, μ x ^ (q x).val) *
        Real.exp ((m : ℝ) * shannonEntropy μ) := by
      rw [mul_assoc, mul_comm (∏ x : Γ, μ x ^ (q x).val), hinv, mul_one]
    _ ≤ 1 * Real.exp ((m : ℝ) * shannonEntropy μ) :=
      mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
    _ = _ := one_mul _

private lemma bernoulliWeight_nonneg {α : Type*} [Fintype α] {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : α → Bool) : 0 ≤ bernoulliWeight p S :=
  Finset.prod_nonneg fun a _ => by cases S a <;> simp <;> linarith

private lemma sum_bernoulliWeight_subset {α : Type*} [Fintype α] [DecidableEq α]
    (p : ℝ) (T : Finset α) :
    ∑ S ∈ Finset.univ.filter (fun S : α → Bool => ∀ x ∈ T, S x = true),
        bernoulliWeight p S = p ^ T.card := by
  classical
  have h1 : ∑ S ∈ Finset.univ.filter (fun S : α → Bool => ∀ x ∈ T, S x = true),
      bernoulliWeight p S =
      ∑ S : α → Bool, ∏ a : α, (if S a = true then p else if a ∈ T then 0 else 1 - p) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _
    split_ifs with hT
    · dsimp [bernoulliWeight]
      apply Finset.prod_congr rfl; intro a _
      by_cases ha : S a = true
      · simp [ha]
      · have : a ∉ T := fun hm => ha (hT a hm)
        simp [ha, this]
    · push Not at hT
      obtain ⟨a₀, ha₀, hSa₀⟩ := hT
      symm; apply Finset.prod_eq_zero (Finset.mem_univ a₀)
      simp [hSa₀, ha₀]
  rw [h1, ← Fintype.prod_sum (fun (a : α) (b : Bool) =>
    if b = true then p else if a ∈ T then 0 else 1 - p)]
  have h2 : ∏ a : α, (∑ b : Bool, if b = true then p else if a ∈ T then 0 else 1 - p) =
      ∏ a ∈ T, p := by
    rw [← Finset.prod_subset (Finset.subset_univ T)]
    · apply Finset.prod_congr rfl; intro a ha; simp [ha]
    · intro a _ ha; simp [ha]
  rw [h2, Finset.prod_const]

private lemma sum_bernoulliWeight_eq_one {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S : α → Bool, bernoulliWeight p S = 1 := by
  simpa using sum_bernoulliWeight_subset (α := α) p ∅

private lemma bernoulli_card_moments {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    (∑ S : α → Bool, bernoulliWeight p S *
        ((Finset.univ.filter fun x => S x = true).card : ℝ) = p * (Fintype.card α : ℝ)) ∧
    (∑ S : α → Bool, bernoulliWeight p S *
        (((Finset.univ.filter fun x => S x = true).card : ℝ) - p * (Fintype.card α : ℝ)) ^ 2 ≤
      p * (Fintype.card α : ℝ)) := by
  have hind : ∀ T : Finset α,
      ∑ S : α → Bool, bernoulliWeight p S * (if ∀ x ∈ T, S x = true then (1 : ℝ) else 0) =
        p ^ T.card := fun T => by
    rw [← sum_bernoulliWeight_subset p T, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring
  have hcard_eq : ∀ S : α → Bool,
      ((Finset.univ.filter fun x => S x = true).card : ℝ) =
        ∑ x : α, if S x = true then (1 : ℝ) else 0 := fun S => by
    simp [Finset.sum_boole]
  have hmean : ∑ S : α → Bool, bernoulliWeight p S *
      ((Finset.univ.filter fun x => S x = true).card : ℝ) = p * (Fintype.card α : ℝ) := by
    simp_rw [hcard_eq, Finset.mul_sum]; rw [Finset.sum_comm]
    have hx : ∀ x : α, ∑ S : α → Bool,
        bernoulliWeight p S * (if S x = true then (1 : ℝ) else 0) = p := fun x => by
      simpa using hind {x}
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_comm]
  refine ⟨hmean, ?_⟩
  have hsq : ∑ S : α → Bool, bernoulliWeight p S *
      ((Finset.univ.filter fun x => S x = true).card : ℝ) ^ 2 =
      p * (Fintype.card α : ℝ) + p ^ 2 * ((Fintype.card α : ℝ) ^ 2 - (Fintype.card α : ℝ)) := by
    have hexp : ∀ S : α → Bool,
        bernoulliWeight p S * ((Finset.univ.filter fun x => S x = true).card : ℝ) ^ 2 =
        ∑ x : α, ∑ y : α, bernoulliWeight p S *
          (if S x = true ∧ S y = true then (1 : ℝ) else 0) := fun S => by
      rw [hcard_eq, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      by_cases hx : S x = true <;> by_cases hy : S y = true <;> simp [hx, hy]
    simp_rw [hexp]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
    have hpair : ∀ x y : α, ∑ S : α → Bool,
        bernoulliWeight p S * (if S x = true ∧ S y = true then (1 : ℝ) else 0) =
        if x = y then p else p ^ 2 := fun x y => by
      have h := hind {x, y}
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
      rw [h]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, Finset.card_pair hxy]
    simp_rw [hpair]
    have hsplit : ∑ x : α, ∑ y : α, (if x = y then p else p ^ 2) =
        ∑ _x : α, (p + p ^ 2 * ((Fintype.card α : ℝ) - 1)) := by
      apply Finset.sum_congr rfl; intro x _
      have : ∑ y : α, (if x = y then p else p ^ 2) =
          ∑ y : α, (p ^ 2 + if x = y then p - p ^ 2 else 0) := by
        apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
      rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ite_true]
      simp; ring
    exact hsplit.trans (by simp; ring)
  have hvar : ∑ S : α → Bool, bernoulliWeight p S *
      (((Finset.univ.filter fun x => S x = true).card : ℝ) - p * (Fintype.card α : ℝ)) ^ 2 =
      (∑ S : α → Bool, bernoulliWeight p S *
        ((Finset.univ.filter fun x => S x = true).card : ℝ) ^ 2) -
      2 * (p * (Fintype.card α : ℝ)) * (∑ S : α → Bool, bernoulliWeight p S *
        ((Finset.univ.filter fun x => S x = true).card : ℝ)) +
      (p * (Fintype.card α : ℝ)) ^ 2 * (∑ S : α → Bool, bernoulliWeight p S) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro S _; ring
  rw [hvar, hsq, hmean, sum_bernoulliWeight_eq_one]
  nlinarith [sq_nonneg p, Nat.cast_nonneg (α := ℝ) (Fintype.card α)]

/-- Correlation adjacency on `Fin m → Bool`: `⟨x, y⟩ ≥ z * m`. -/
private def hammingAdj {m : ℕ} (z : ℝ) (x y : Fin m → Bool) : Prop :=
  z * (m : ℝ) ≤ ∑ c : Fin m, degSign (x c) * degSign (y c)

/-- Randomly thinned Hamming bipartite host. -/
private def hammingGraph {m : ℕ} (z : ℝ) (SX SY : (Fin m → Bool) → Bool) :
    BipGraph { x : Fin m → Bool // SX x = true } { y : Fin m → Bool // SY y = true } where
  adj x y := hammingAdj z x.1 y.1

private lemma hamming_degree_const {m : ℕ} (z : ℝ) (x : Fin m → Bool) :
    (open Classical in (Finset.univ.filter fun y : Fin m → Bool => hammingAdj z x y).card) =
      (open Classical in (Finset.univ.filter fun y : Fin m → Bool => z * (m : ℝ) ≤ degSignSum y).card) := by
  classical
  let e : (Fin m → Bool) ≃ (Fin m → Bool) :=
    { toFun := fun y c => if x c then y c else !y c
      invFun := fun y c => if x c then y c else !y c
      left_inv := fun y => by ext c; dsimp only; cases x c <;> simp
      right_inv := fun y => by ext c; dsimp only; cases x c <;> simp }
  apply Finset.card_bij (fun y _ => e y)
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq : ∑ c : Fin m, degSign (x c) * degSign (y c) = degSignSum (e y) := by
      dsimp only [degSignSum, e]
      apply Finset.sum_congr rfl; intro c _
      change degSign (x c) * degSign (y c) = degSign (if x c = true then y c else !y c)
      cases x c <;> cases y c <;> norm_num [degSign]
    rw [← heq]; exact hy.2
  · intro y₁ _ y₂ _ h; exact e.injective h
  · intro y hy
    refine ⟨e y, ?_, e.left_inv y⟩
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have heq : degSignSum y = ∑ c : Fin m, degSign (x c) * degSign (e y c) := by
      dsimp only [degSignSum, e]
      apply Finset.sum_congr rfl; intro c _
      change degSign (y c) = degSign (x c) * degSign (if x c = true then y c else !y c)
      cases x c <;> cases y c <;> norm_num [degSign]
    change z * (m : ℝ) ≤ ∑ c : Fin m, degSign (x c) * degSign (e y c)
    rw [← heq]; exact hy.2

/-- Helper: mean and variance of the thinned Hamming edge count. -/
private lemma hamming_edge_moments {m D : ℕ} {z p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hD : D = (Finset.univ.filter fun y : Fin m → Bool => z * (m : ℝ) ≤ degSignSum y).card) :
    let W := Fin m → Bool
    let wt : (W → Bool) × (W → Bool) → ℝ := fun S => bernoulliWeight p S.1 * bernoulliWeight p S.2
    let ec : (W → Bool) × (W → Bool) → ℝ := fun S =>
      open Classical in
      ∑ x : W, ∑ y : W, if hammingAdj z x y ∧ S.1 x = true ∧ S.2 y = true then (1 : ℝ) else 0
    let μE : ℝ := p ^ 2 * (2 : ℝ) ^ m * (D : ℝ)
    (∑ S, wt S * ec S = μE) ∧
    (∑ S, wt S * (ec S - μE) ^ 2 ≤ μE + 2 * μE ^ 2 / ((2 : ℝ) ^ m * p)) := by
  classical
  intro W wt ec μE
  have hwt_sum : ∑ S : (W → Bool) × (W → Bool), wt S = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [wt, ← Finset.mul_sum, sum_bernoulliWeight_eq_one, mul_one, sum_bernoulliWeight_eq_one]
  have hcardW : (Fintype.card W : ℝ) = (2 : ℝ) ^ m := by
    simp [W, Fintype.card_bool, Fintype.card_fin]
  have hind1 : ∀ T : Finset W,
      ∑ S : W → Bool, bernoulliWeight p S * (if ∀ x ∈ T, S x = true then (1 : ℝ) else 0) =
        p ^ T.card := fun T => by
    rw [← sum_bernoulliWeight_subset p T, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _; split_ifs <;> ring
  have hdeg_x : ∀ x : W,
      (∑ y : W, if hammingAdj z x y then (1 : ℝ) else 0) = (D : ℝ) := fun x => by
    rw [Finset.sum_boole, hD]; exact_mod_cast hamming_degree_const z x
  have hdeg_y : ∀ y : W,
      (∑ x : W, if hammingAdj z x y then (1 : ℝ) else 0) = (D : ℝ) := fun y => by
    have : ∀ x : W, hammingAdj z x y ↔ hammingAdj z y x := fun x => by
      dsimp only [hammingAdj]
      have hcomm : ∑ c : Fin m, degSign (x c) * degSign (y c) =
          ∑ c : Fin m, degSign (y c) * degSign (x c) :=
        Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [hcomm]
    simp_rw [this]; exact hdeg_x y
  have hec_mean : ∑ S : (W → Bool) × (W → Bool), wt S * ec S = μE := by
    simp_rw [ec, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
    have hterm : ∀ x y : W, ∑ S : (W → Bool) × (W → Bool),
        wt S * (if hammingAdj z x y ∧ S.1 x = true ∧ S.2 y = true then (1 : ℝ) else 0) =
        if hammingAdj z x y then p ^ 2 else 0 := fun x y => by
      by_cases hxy : hammingAdj z x y
      · simp only [hxy, true_and, ↓reduceIte]
        rw [Fintype.sum_prod_type]
        have hf : ∑ S₁ : W → Bool, ∑ S₂ : W → Bool,
            wt (S₁, S₂) * (if S₁ x = true ∧ S₂ y = true then (1 : ℝ) else 0) =
            (∑ S₁ : W → Bool, bernoulliWeight p S₁ * (if S₁ x = true then (1 : ℝ) else 0)) *
            (∑ S₂ : W → Bool, bernoulliWeight p S₂ * (if S₂ y = true then (1 : ℝ) else 0)) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro S₁ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S₂ _
          dsimp only [wt]
          by_cases h1 : S₁ x = true <;> by_cases h2 : S₂ y = true <;> simp [h1, h2]
        rw [hf]
        have hx : ∑ S₁ : W → Bool, bernoulliWeight p S₁ * (if S₁ x = true then (1 : ℝ) else 0) = p := by
          simpa using hind1 {x}
        have hy : ∑ S₂ : W → Bool, bernoulliWeight p S₂ * (if S₂ y = true then (1 : ℝ) else 0) = p := by
          simpa using hind1 {y}
        rw [hx, hy, sq]
      · simp [hxy]
    simp_rw [hterm]
    calc
      ∑ x : W, ∑ y : W, (if hammingAdj z x y then p ^ 2 else 0) =
          p ^ 2 * ∑ x : W, ∑ y : W, (if hammingAdj z x y then (1 : ℝ) else 0) := by
        simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
      _ = μE := by
        simp only [hdeg_x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardW, μE]; ring
  refine ⟨hec_mean, ?_⟩
  have hvar_eq : ∑ S, wt S * (ec S - μE) ^ 2 = (∑ S, wt S * ec S ^ 2) - μE ^ 2 := by
    have : ∑ S, wt S * (ec S - μE) ^ 2 =
        (∑ S, wt S * ec S ^ 2) - 2 * μE * (∑ S, wt S * ec S) + μE ^ 2 * (∑ S, wt S) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro S _; ring
    rw [this, hec_mean, hwt_sum]; ring
  rw [hvar_eq]
  have hpair1 : ∀ u v : W, ∑ S : W → Bool,
      bernoulliWeight p S * (if S u = true ∧ S v = true then (1 : ℝ) else 0) =
      if u = v then p else p ^ 2 := fun u v => by
    have h := hind1 {u, v}
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
    rw [h]; by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Finset.card_pair huv]
  let E := Finset.univ.filter fun q : W × W => hammingAdj z q.1 q.2
  have hEcard : (E.card : ℝ) = (2 : ℝ) ^ m * (D : ℝ) := by
    dsimp only [E]
    rw [← Finset.sum_boole (R := ℝ) (s := (Finset.univ : Finset (W × W)))
      (p := fun q => hammingAdj z q.1 q.2), Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl fun x _ => hdeg_x x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardW]
  have hec_E : ∀ S, ec S = ∑ q ∈ E, if S.1 q.1 = true ∧ S.2 q.2 = true then (1 : ℝ) else 0 :=
    fun S => by
      dsimp only [ec, E]; rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _
      by_cases h1 : hammingAdj z x y <;> by_cases h2 : S.1 x = true <;>
        by_cases h3 : S.2 y = true <;> simp [h1, h2, h3]
  have hsq_eq : ∑ S, wt S * ec S ^ 2 =
      ∑ q₁ ∈ E, ∑ q₂ ∈ E,
        (if q₁.1 = q₂.1 then p else p ^ 2) * (if q₁.2 = q₂.2 then p else p ^ 2) := by
    have hexp : ∀ S, wt S * ec S ^ 2 = ∑ q₁ ∈ E, ∑ q₂ ∈ E,
        wt S * (if S.1 q₁.1 = true ∧ S.1 q₂.1 = true then (1 : ℝ) else 0) *
          (if S.2 q₁.2 = true ∧ S.2 q₂.2 = true then (1 : ℝ) else 0) := fun S => by
      rw [hec_E, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q₁ _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q₂ _
      by_cases a1 : S.1 q₁.1 = true <;> by_cases a2 : S.2 q₁.2 = true <;>
        by_cases b1 : S.1 q₂.1 = true <;> by_cases b2 : S.2 q₂.2 = true <;>
        simp [a1, a2, b1, b2]
    simp_rw [hexp]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro q₂ _
    rw [Fintype.sum_prod_type, ← hpair1 q₁.1 q₂.1, ← hpair1 q₁.2 q₂.2, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro S₁ _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro S₂ _
    dsimp only [wt]; ring
  have hμE_sq : μE ^ 2 = ∑ _q₁ ∈ E, ∑ _q₂ ∈ E, p ^ 4 := by simp [μE, hEcard]; ring
  calc
    (∑ S, wt S * ec S ^ 2) - μE ^ 2 =
        ∑ q₁ ∈ E, ∑ q₂ ∈ E,
          ((if q₁.1 = q₂.1 then p else p ^ 2) * (if q₁.2 = q₂.2 then p else p ^ 2) - p ^ 4) := by
      rw [hsq_eq, hμE_sq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_sub_distrib]
    _ ≤ μE + 2 * μE ^ 2 / ((2 : ℝ) ^ m * p) := by
      have _ := hp1
      have hpt : ∀ q₁ ∈ E, ∀ q₂ ∈ E,
          (if q₁.1 = q₂.1 then p else p ^ 2) * (if q₁.2 = q₂.2 then p else p ^ 2) - p ^ 4 ≤
          (if q₁ = q₂ then p ^ 2 else 0) + (if q₁.1 = q₂.1 then p ^ 3 else 0) +
            (if q₁.2 = q₂.2 then p ^ 3 else 0) := by
        intro q₁ _ q₂ _
        have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp0.le 3
        have hp4 : 0 ≤ p ^ 4 := pow_nonneg hp0.le 4
        by_cases h1 : q₁.1 = q₂.1 <;> by_cases h2 : q₁.2 = q₂.2
        · have heq : q₁ = q₂ := Prod.ext h1 h2
          simp only [heq, ↓reduceIte]
          linarith only [hp3, hp4, show p * p = p ^ 2 from (sq p).symm]
        · have hne : q₁ ≠ q₂ := fun h => h2 (congrArg Prod.snd h)
          simp only [h1, h2, hne, ite_true, ite_false, zero_add, add_zero]
          linarith only [hp4, show p * p ^ 2 = p ^ 3 by ring]
        · have hne : q₁ ≠ q₂ := fun h => h1 (congrArg Prod.fst h)
          simp only [h1, h2, hne, ite_true, ite_false, zero_add, add_zero]
          linarith only [hp4, show p ^ 2 * p = p ^ 3 by ring]
        · have hne : q₁ ≠ q₂ := fun h => h1 (congrArg Prod.fst h)
          simp only [h1, h2, hne, ite_false, add_zero]
          linarith only [show p ^ 2 * p ^ 2 = p ^ 4 by ring]
      calc
        ∑ q₁ ∈ E, ∑ q₂ ∈ E, _ ≤ ∑ q₁ ∈ E, ∑ q₂ ∈ E,
            ((if q₁ = q₂ then p ^ 2 else 0) + (if q₁.1 = q₂.1 then p ^ 3 else 0) +
              (if q₁.2 = q₂.2 then p ^ 3 else 0)) :=
          Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => hpt q₁ hq₁ q₂ hq₂
        _ = p ^ 2 * (E.card : ℝ) + p ^ 3 * (E.card : ℝ) * (D : ℝ) +
            p ^ 3 * (E.card : ℝ) * (D : ℝ) := by
          simp only [Finset.sum_add_distrib]
          congr 1
          · congr 1
            · calc
                ∑ q₁ ∈ E, ∑ q₂ ∈ E, (if q₁ = q₂ then p ^ 2 else 0) = ∑ _q₁ ∈ E, p ^ 2 :=
                  Finset.sum_congr rfl fun q₁ hq₁ => by rw [Finset.sum_ite_eq]; exact ite_eq_left hq₁
                _ = p ^ 2 * (E.card : ℝ) := by simp [mul_comm]
            · have h1 : ∀ q₁ ∈ E, ∑ q₂ ∈ E, (if q₁.1 = q₂.1 then p ^ 3 else 0) = p ^ 3 * (D : ℝ) := by
                intro q₁ _
                rw [Finset.sum_filter, Fintype.sum_prod_type]
                calc
                  ∑ x : W, ∑ y : W, (if hammingAdj z x y then if q₁.1 = x then p ^ 3 else 0 else 0) =
                      ∑ x : W, if q₁.1 = x then
                        p ^ 3 * ∑ y : W, (if hammingAdj z x y then (1 : ℝ) else 0) else 0 := by
                    apply Finset.sum_congr rfl; intro x _
                    by_cases hx : q₁.1 = x
                    · simp only [hx, ↓reduceIte, Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
                    · simp [hx]
                  _ = p ^ 3 * (D : ℝ) := by simp_rw [hdeg_x]; rw [Finset.sum_ite_eq]; simp
              rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; ring
          · have h2 : ∀ q₁ ∈ E, ∑ q₂ ∈ E, (if q₁.2 = q₂.2 then p ^ 3 else 0) = p ^ 3 * (D : ℝ) := by
              intro q₁ _
              rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
              calc
                ∑ y : W, ∑ x : W, (if hammingAdj z x y then if q₁.2 = y then p ^ 3 else 0 else 0) =
                    ∑ y : W, if q₁.2 = y then
                      p ^ 3 * ∑ x : W, (if hammingAdj z x y then (1 : ℝ) else 0) else 0 := by
                  apply Finset.sum_congr rfl; intro y _
                  by_cases hy : q₁.2 = y
                  · simp only [hy, ↓reduceIte, Finset.mul_sum]
                    apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
                  · simp [hy]
                _ = p ^ 3 * (D : ℝ) := by simp_rw [hdeg_y]; rw [Finset.sum_ite_eq]; simp
            rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; ring
        _ = μE + 2 * μE ^ 2 / ((2 : ℝ) ^ m * p) := by
          rw [hEcard]; dsimp only [μE]
          field_simp [(by positivity : (2 : ℝ) ^ m * p ≠ 0)]; ring

/-- Helper: per-`ℓ` probability bound for failure of `(G4)`. -/
private lemma hamming_g4_fail_le {m ℓ ℓ_max : ℕ} (hm_ge1 : 1 ≤ m) (hℓ1 : 1 ≤ ℓ) (hℓm : ℓ ≤ ℓ_max)
    {a η p : ℝ} (hη0 : 0 < η) (hp0 : 0 < p) (hp1 : p < 1)
    (hp_def : p = Real.exp ((a - Real.log 2) * (m : ℝ))) :
    let W := Fin m → Bool
    let wt : (W → Bool) × (W → Bool) → ℝ := fun S => bernoulliWeight p S.1 * bernoulliWeight p S.2
    let g4Fail (S : (W → Bool) × (W → Bool)) : Prop :=
      ∃ v : Fin ℓ → ({ x : W // S.1 x = true } ⊕ { y : W // S.2 y = true }),
        Function.Injective v ∧
        shannonEntropy (empLaw (fun c (j : Fin ℓ) => Sum.elim Subtype.val Subtype.val (v j) c)) <
          (Real.log 2 - a - η) * (ℓ : ℝ)
    (open Classical in ∑ S ∈ Finset.univ.filter g4Fail, wt S) ≤
      (2 : ℝ) ^ ℓ_max * ((m : ℝ) + 1) ^ (2 ^ ℓ_max) * Real.exp (-(η * (m : ℝ))) := by
  classical
  intro W wt g4Fail
  have hmr : (0 : ℝ) < (m : ℝ) := by positivity
  have hwt_nn : ∀ S : (W → Bool) × (W → Bool), 0 ≤ wt S := fun S =>
    mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le S.1)
      (bernoulliWeight_nonneg hp0.le hp1.le S.2)
  let Low : Finset (Fin ℓ → W) := Finset.univ.filter fun arr =>
    shannonEntropy (empLaw (fun c j => arr j c)) < (Real.log 2 - a - η) * (ℓ : ℝ)
  let GoodPair : Finset ((Fin ℓ → Bool) × (Fin ℓ → W)) :=
    (Finset.univ ×ˢ Low).filter fun gp => Function.Injective (fun j => (gp.1 j, gp.2 j))
  have hcov : ∑ S ∈ Finset.univ.filter g4Fail, wt S ≤
      ∑ gp ∈ GoodPair, ∑ S ∈ Finset.univ.filter (fun S : (W → Bool) × (W → Bool) =>
        ∀ j : Fin ℓ, (if gp.1 j then S.1 else S.2) (gp.2 j) = true), wt S := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro S _
    by_cases hf : g4Fail S
    · simp only [hf, ↓reduceIte]
      obtain ⟨v, hv_inj, hv_ent⟩ := hf
      let side : Fin ℓ → Bool := fun j => Sum.elim (fun _ => true) (fun _ => false) (v j)
      let arr : Fin ℓ → W := fun j => Sum.elim Subtype.val Subtype.val (v j)
      have hmem : (side, arr) ∈ GoodPair := by
        simp only [GoodPair, Low, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨hv_ent, fun j₁ j₂ h => hv_inj ?_⟩
        have hs := congrArg Prod.fst h
        have ha := congrArg Prod.snd h
        cases h1 : v j₁ with
        | inl x₁ => cases h2 : v j₂ with
          | inl x₂ => simp only [arr, h1, h2, Sum.elim_inl] at ha; exact congrArg Sum.inl (Subtype.ext ha)
          | inr y₂ => simp [side, h1, h2] at hs
        | inr y₁ => cases h2 : v j₂ with
          | inl x₂ => simp [side, h1, h2] at hs
          | inr y₂ => simp only [arr, h1, h2, Sum.elim_inr] at ha; exact congrArg Sum.inr (Subtype.ext ha)
      have hsat : ∀ j : Fin ℓ, (if side j then S.1 else S.2) (arr j) = true := by
        intro j; cases h1 : v j with
        | inl x => simpa [side, arr, h1] using x.2
        | inr y => simpa [side, arr, h1] using y.2
      have hnn : ∀ gp ∈ GoodPair,
          0 ≤ if ∀ j : Fin ℓ, (if gp.1 j then S.1 else S.2) (gp.2 j) = true then wt S else 0 :=
        fun gp _ => by
          by_cases hc : ∀ j : Fin ℓ, (if gp.1 j then S.1 else S.2) (gp.2 j) = true
          · rw [ite_eq_left hc]; exact hwt_nn S
          · rw [ite_eq_right hc]
      calc
        wt S = (if ∀ j : Fin ℓ, (if side j then S.1 else S.2) (arr j) = true then wt S else 0) :=
          (ite_eq_left hsat).symm
        _ ≤ ∑ gp ∈ GoodPair,
              if ∀ j : Fin ℓ, (if gp.1 j then S.1 else S.2) (gp.2 j) = true then wt S else 0 :=
          Finset.single_le_sum hnn hmem
    · simp only [hf, ↓reduceIte]
      exact Finset.sum_nonneg fun gp _ => by
        by_cases hc : ∀ j : Fin ℓ, (if gp.1 j then S.1 else S.2) (gp.2 j) = true
        · rw [ite_eq_left hc]; exact hwt_nn S
        · rw [ite_eq_right hc]
  have hprob_gp : ∀ gp ∈ GoodPair,
      ∑ S ∈ Finset.univ.filter (fun S : (W → Bool) × (W → Bool) =>
        ∀ j : Fin ℓ, (if gp.1 j then S.1 else S.2) (gp.2 j) = true), wt S = p ^ ℓ := by
    intro ⟨side, arr⟩ hgp
    have hinj : Function.Injective (fun j => (side j, arr j)) := (Finset.mem_filter.mp hgp).2
    let TX : Finset W := (Finset.univ.filter fun j => side j = true).image arr
    let TY : Finset W := (Finset.univ.filter fun j => side j = false).image arr
    have hTXc : TX.card = (Finset.univ.filter fun j => side j = true).card := by
      apply Finset.card_image_of_injOn; intro j₁ h1 j₂ h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hinj (Prod.ext (h1.trans h2.symm) heq)
    have hTYc : TY.card = (Finset.univ.filter fun j => side j = false).card := by
      apply Finset.card_image_of_injOn; intro j₁ h1 j₂ h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hinj (Prod.ext (h1.trans h2.symm) heq)
    have hsumc : TX.card + TY.card = ℓ := by
      rw [hTXc, hTYc]
      simpa [Bool.not_eq_true] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
          (p := fun j => side j = true)
    have hfac : ∑ S ∈ Finset.univ.filter (fun S : (W → Bool) × (W → Bool) =>
          ∀ j : Fin ℓ, (if side j then S.1 else S.2) (arr j) = true), wt S =
        (∑ S₁ ∈ Finset.univ.filter (fun S₁ : W → Bool => ∀ x ∈ TX, S₁ x = true),
          bernoulliWeight p S₁) *
        (∑ S₂ ∈ Finset.univ.filter (fun S₂ : W → Bool => ∀ y ∈ TY, S₂ y = true),
          bernoulliWeight p S₂) := by
      rw [Finset.sum_mul, Finset.sum_filter, Fintype.sum_prod_type]
      simp_rw [Finset.sum_filter, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro S₁ _
      have hiff : ∀ S₂ : W → Bool, (∀ j : Fin ℓ, (if side j then S₁ else S₂) (arr j) = true) ↔
          (∀ x ∈ TX, S₁ x = true) ∧ (∀ y ∈ TY, S₂ y = true) := by
        intro S₂
        simp only [TX, TY, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          forall_exists_index, and_imp]
        constructor
        · intro h; refine ⟨fun x j hj hxj => by rw [← hxj]; simpa [hj] using h j,
            fun y j hj hyj => by rw [← hyj]; simpa [hj] using h j⟩
        · rintro ⟨h1, h2⟩ j; cases hs : side j with
          | true => simpa [hs] using h1 (arr j) j hs rfl
          | false => simpa [hs] using h2 (arr j) j hs rfl
      by_cases h1 : ∀ x ∈ TX, S₁ x = true
      · rw [ite_eq_left h1]
        apply Finset.sum_congr rfl; intro S₂ _
        by_cases h2 : ∀ y ∈ TY, S₂ y = true
        · rw [ite_eq_left ((hiff S₂).mpr ⟨h1, h2⟩), ite_eq_left h2]
        · rw [ite_eq_right (fun hp => h2 ((hiff S₂).mp hp).2), ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1]; apply Finset.sum_eq_zero; intro S₂ _
        simp [hiff S₂, h1]
    rw [hfac, sum_bernoulliWeight_subset, sum_bernoulliWeight_subset, ← pow_add, hsumc]
  let Γ := Fin ℓ → Bool
  let BadTypes : Finset (Γ → Fin (m + 1)) := Finset.univ.filter fun q =>
    ∑ x : Γ, (q x).val = m ∧
    shannonEntropy (fun x : Γ => ((q x).val : ℝ) / (m : ℝ)) < (Real.log 2 - a - η) * (ℓ : ℝ)
  have hLow_le : (Low.card : ℝ) ≤
      ((m : ℝ) + 1) ^ (2 ^ ℓ) * Real.exp ((m : ℝ) * ((Real.log 2 - a - η) * (ℓ : ℝ))) := by
    let Low' := Finset.univ.filter fun arr : Fin m → Γ =>
      shannonEntropy (empLaw arr) < (Real.log 2 - a - η) * (ℓ : ℝ)
    have hcard_eq : Low.card = Low'.card := by
      apply Finset.card_bij (fun (arr : Fin ℓ → W) _ => (fun c j => arr j c : Fin m → Γ))
      · intro arr harr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp harr).2⟩
      · intro a₁ _ a₂ _ h; ext j c; exact congrFun (congrFun h c) j
      · intro arr harr
        exact ⟨fun j c => arr c j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp harr).2⟩, rfl⟩
    rw [hcard_eq]
    let fiber (q : Γ → Fin (m + 1)) := Finset.univ.filter fun arr : Fin m → Γ =>
      ∀ x : Γ, (Finset.univ.filter fun c : Fin m => arr c = x).card = (q x).val
    have hsub : Low' ⊆ BadTypes.biUnion fiber := by
      intro arr harr
      simp only [Low', Finset.mem_filter, Finset.mem_univ, true_and] at harr
      rw [Finset.mem_biUnion]
      let q : Γ → Fin (m + 1) := fun x =>
        ⟨(Finset.univ.filter fun c : Fin m => arr c = x).card,
          Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩
      refine ⟨q, ?_, by simp [fiber, q]⟩
      simp only [BadTypes, Finset.mem_filter, Finset.mem_univ, true_and, q]
      refine ⟨?_, harr⟩
      rw [← Finset.card_eq_sum_card_fiberwise (f := arr) (t := (Finset.univ : Finset Γ))
        (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hle_sum : (Low'.card : ℝ) ≤ ∑ q ∈ BadTypes, ((fiber q).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc
      (Low'.card : ℝ) ≤ ∑ _q ∈ BadTypes,
          Real.exp ((m : ℝ) * ((Real.log 2 - a - η) * (ℓ : ℝ))) := by
        refine hle_sum.trans (Finset.sum_le_sum fun q hq => ?_)
        obtain ⟨hqm, hqe⟩ := (Finset.mem_filter.mp hq).2
        exact (card_arrays_of_type_le hm_ge1 q hqm).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hqe.le hmr.le))
      _ = (BadTypes.card : ℝ) * Real.exp ((m : ℝ) * ((Real.log 2 - a - η) * (ℓ : ℝ))) := by simp
      _ ≤ ((m : ℝ) + 1) ^ (2 ^ ℓ) * Real.exp ((m : ℝ) * ((Real.log 2 - a - η) * (ℓ : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hc : BadTypes.card ≤ (m + 1) ^ (2 ^ ℓ) := by
          calc BadTypes.card ≤ Fintype.card (Γ → Fin (m + 1)) := Finset.card_le_univ _
            _ = (m + 1) ^ (2 ^ ℓ) := by simp [Γ, Fintype.card_bool, Fintype.card_fin]
        exact_mod_cast hc
  have hGP_card : (GoodPair.card : ℝ) ≤ (2 : ℝ) ^ ℓ * (Low.card : ℝ) := by
    have h1 : GoodPair.card ≤ 2 ^ ℓ * Low.card := by
      calc GoodPair.card ≤ ((Finset.univ : Finset (Fin ℓ → Bool)) ×ˢ Low).card :=
            Finset.card_filter_le _ _
        _ = 2 ^ ℓ * Low.card := by simp [Finset.card_product]
    exact_mod_cast h1
  have hp_ell : p ^ ℓ = Real.exp ((a - Real.log 2) * (m : ℝ) * (ℓ : ℝ)) := by
    rw [hp_def, ← Real.exp_nat_mul]; congr 1; ring
  calc
    ∑ S ∈ Finset.univ.filter g4Fail, wt S ≤ (GoodPair.card : ℝ) * p ^ ℓ := by
      refine hcov.trans ?_
      rw [Finset.sum_congr rfl hprob_gp, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ ℓ * (((m : ℝ) + 1) ^ (2 ^ ℓ) *
          Real.exp ((m : ℝ) * ((Real.log 2 - a - η) * (ℓ : ℝ)))) * p ^ ℓ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact hGP_card.trans (mul_le_mul_of_nonneg_left hLow_le (by positivity))
    _ = (2 : ℝ) ^ ℓ * ((m : ℝ) + 1) ^ (2 ^ ℓ) * Real.exp (-(η * (m : ℝ) * (ℓ : ℝ))) := by
      rw [hp_ell, mul_assoc ((2 : ℝ) ^ ℓ), mul_assoc ((2 : ℝ) ^ ℓ),
        mul_assoc (((m : ℝ) + 1) ^ (2 ^ ℓ)), ← Real.exp_add]
      congr 2; congr 1; ring
    _ ≤ (2 : ℝ) ^ ℓ_max * ((m : ℝ) + 1) ^ (2 ^ ℓ_max) * Real.exp (-(η * (m : ℝ))) := by
      have h2 : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ℓ_max := pow_le_pow_right₀ (by norm_num) hℓm
      have hm1 : ((m : ℝ) + 1) ^ (2 ^ ℓ) ≤ ((m : ℝ) + 1) ^ (2 ^ ℓ_max) :=
        pow_le_pow_right₀ (by linarith only [hmr]) (Nat.pow_le_pow_right (by norm_num) hℓm)
      have he : Real.exp (-(η * (m : ℝ) * (ℓ : ℝ))) ≤ Real.exp (-(η * (m : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hℓ1r : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ1
        have hηm : 0 ≤ η * (m : ℝ) := (mul_pos hη0 hmr).le
        linarith only [mul_le_mul_of_nonneg_left hℓ1r hηm]
      exact mul_le_mul (mul_le_mul h2 hm1 (by positivity) (by positivity)) he
        (Real.exp_pos _).le (by positivity)

/-- Existence of a thinned Hamming host with few vertices, many edges, and `(G4)`. -/
private lemma exists_hamming_host {α z a η : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1)
    (ha0 : 0 < a) (ha_log : a < Real.log 2) (hη0 : 0 < η)
    (hIa : binRate z < α * a) (hα1 : α < 1)
    (ℓ_max : ℕ) :
    let δ_gap : ℝ := (α * a - binRate z) / 2
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ SX SY : (Fin m → Bool) → Bool,
        (open Classical in
          ((Fintype.card { x : Fin m → Bool // SX x = true } : ℝ) +
            (Fintype.card { y : Fin m → Bool // SY y = true } : ℝ) ≤
            3 * Real.exp (a * (m : ℝ))) ∧
          Real.exp ((2 * a - binRate z - δ_gap) * (m : ℝ)) ≤
            ((hammingGraph z SX SY).edgeCount : ℝ) ∧
          ∀ (ℓ : ℕ), ℓ ≤ ℓ_max →
            ∀ v : Fin ℓ → ({ x : Fin m → Bool // SX x = true } ⊕
              { y : Fin m → Bool // SY y = true }),
              Function.Injective v →
              (Real.log 2 - a - η) * (ℓ : ℝ) ≤
                shannonEntropy (empLaw (fun c (j : Fin ℓ) =>
                  Sum.elim Subtype.val Subtype.val (v j) c))) := by
  classical
  intro δ_gap
  have hδg : 0 < δ_gap := by dsimp [δ_gap]; linarith
  have h2aI : 0 < 2 * a - binRate z - δ_gap := by
    have hαa : α * a < a := mul_lt_of_lt_one_left ha0 hα1
    have hba : binRate z < a := hIa.trans hαa
    dsimp [δ_gap]; linarith only [hαa, hba, ha0, hIa]
  set C_z : ℝ := Real.log (4 / (1 - z))
  have hCz0 : 0 ≤ C_z := Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith)
  -- Thresholds for `m`.
  obtain ⟨m₁, hm₁⟩ := exists_const_pow_lt_exp (64 : ℝ) 0 ha0
  obtain ⟨m₂, hm₂⟩ := exists_const_pow_lt_exp (2 * Real.exp (2 * C_z)) 1 hδg
  obtain ⟨m₃, hm₃⟩ := exists_const_pow_lt_exp (32 : ℝ) 0 h2aI
  obtain ⟨m₄, hm₄⟩ := exists_const_pow_lt_exp
    (4 * (ℓ_max : ℝ) * (2 : ℝ) ^ ℓ_max) (2 ^ ℓ_max) hη0
  let m₅ : ℕ := Nat.ceil (4 / (1 - z)) + 1
  let m₀ : ℕ := max 1 (max m₁ (max m₂ (max m₃ (max m₄ m₅))))
  refine ⟨m₀, le_max_left _ _, fun m hm => ?_⟩
  have hm_ge1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm_1 : m₁ ≤ m := by omega
  have hm_2 : m₂ ≤ m := by omega
  have hm_3 : m₃ ≤ m := by omega
  have hm_4 : m₄ ≤ m := by omega
  have hm_5 : m₅ ≤ m := by omega
  have hmr : (0 : ℝ) < (m : ℝ) := by positivity
  let p : ℝ := Real.exp ((a - Real.log 2) * (m : ℝ))
  have hp0 : 0 < p := Real.exp_pos _
  have hp1 : p < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hmr)
  have hcardW : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have h2mp : (2 : ℝ) ^ m * p = Real.exp (a * (m : ℝ)) := by
    dsimp [p]
    rw [show (2 : ℝ) ^ m = Real.exp (Real.log 2 * (m : ℝ)) by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]]
    rw [← Real.exp_add]; congr 1; ring
  have heam_pos : 0 < Real.exp (a * (m : ℝ)) := Real.exp_pos _
  have heam_gt : 64 < Real.exp (a * (m : ℝ)) := by simpa using hm₁ m hm_1
  -- Lower bound unthinned degree `D`.
  let D : ℕ := (Finset.univ.filter fun y : Fin m → Bool => z * (m : ℝ) ≤ degSignSum y).card
  let k : ℕ := Nat.ceil ((1 + z) * (m : ℝ) / 2)
  have hm_big : 4 / (1 - z) < (m : ℝ) := by
    have h1 : 4 / (1 - z) ≤ (Nat.ceil (4 / (1 - z)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 / (1 - z)) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_5
    linarith
  have hk_lo : (1 + z) * (m : ℝ) / 2 ≤ (k : ℝ) := Nat.le_ceil _
  have hk_hi : (k : ℝ) < (1 + z) * (m : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1mz_m : 4 < (1 - z) * (m : ℝ) := by
    have := (div_lt_iff₀ (show 0 < 1 - z by linarith only [hz1])).mp hm_big
    linarith only [this, mul_comm (m : ℝ) (1 - z)]
  have hk_lt_m : k < m := by
    have : (k : ℝ) < (m : ℝ) := by linarith only [hk_hi, h1mz_m]
    exact_mod_cast this
  have hD_ge_ch : m.choose k ≤ D := by
    let fk : Finset (Finset (Fin m)) := Finset.powersetCard k Finset.univ
    rw [show m.choose k = fk.card by simp [fk]]
    apply Finset.card_le_card_of_injOn (fun A (c : Fin m) => decide (c ∈ A))
    · intro A hA
      simp only [fk, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [degSignSum_eq_two_mul_card_sub]
      have hfc : (Finset.univ.filter fun c : Fin m => decide (c ∈ A) = true).card = k := by
        simpa [decide_eq_true_eq] using hA
      rw [hfc]; linarith
    · intro A₁ _ A₂ _ h
      ext c
      have := congrFun h c
      simpa using this
  have hk_pos : 1 ≤ k := by
    have : (0 : ℝ) < (k : ℝ) := by nlinarith
    exact_mod_cast this
  let z' : ℝ := 2 * (k : ℝ) / (m : ℝ) - 1
  have hz'_ge : z ≤ z' := by
    dsimp [z']; rw [le_sub_iff_add_le, le_div_iff₀ hmr]; linarith
  have hz'_le : z' ≤ z + 2 / (m : ℝ) := by
    dsimp [z']; rw [sub_le_iff_le_add]; field_simp [hmr.ne']; linarith
  have hz'_mid : z' ≤ (1 + z) / 2 := by
    have : 2 / (m : ℝ) ≤ (1 - z) / 2 := by rw [div_le_div_iff₀ hmr (by norm_num)]; linarith only [h1mz_m]
    dsimp [z'] at hz'_le ⊢; linarith only [hz'_le, this]
  have hI_diff : binRate z' - binRate z ≤ 2 * C_z / (m : ℝ) := by
    have h1 := binRate_sub_le hz0.le hz'_ge hz'_mid hz1
    dsimp [C_z]
    calc
      binRate z' - binRate z ≤ C_z * (z' - z) := h1
      _ ≤ C_z * (2 / (m : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hCz0
      _ = 2 * C_z / (m : ℝ) := by ring
  have hD_lb : ((m : ℝ) + 1)⁻¹ * Real.exp (-(2 * C_z)) * (2 : ℝ) ^ m *
      Real.exp (-((m : ℝ) * binRate z)) ≤ (D : ℝ) := by
    have hbm := binom_mode_ge m k hk_lt_m.le
    have hpk : 0 < (k : ℝ) / (m : ℝ) := by positivity
    have hqm : 0 < ((m - k : ℕ) : ℝ) / (m : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk_lt_m)) hmr
    have hpz : 1 + z' = 2 * ((k : ℝ) / (m : ℝ)) := by dsimp [z']; ring
    have hqz : 1 - z' = 2 * (((m - k : ℕ) : ℝ) / (m : ℝ)) := by
      rw [Nat.cast_sub hk_lt_m.le]; dsimp [z']; field_simp [hmr.ne']; ring
    have hpow_eq : (2 : ℝ) ^ m * (((k : ℝ) / (m : ℝ)) ^ k *
        (((m - k : ℕ) : ℝ) / (m : ℝ)) ^ (m - k)) = Real.exp ((m : ℝ) * binRate z') := by
      have h2split : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk_lt_m.le]
      rw [h2split, show (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) *
          (((k : ℝ) / (m : ℝ)) ^ k * (((m - k : ℕ) : ℝ) / (m : ℝ)) ^ (m - k)) =
          (2 * ((k : ℝ) / (m : ℝ))) ^ k * (2 * (((m - k : ℕ) : ℝ) / (m : ℝ))) ^ (m - k) by
        rw [mul_pow, mul_pow]; ring]
      rw [← hpz, ← hqz, ← Real.exp_log (pow_pos (by linarith) k),
        ← Real.exp_log (pow_pos (by linarith) (m - k)), ← Real.exp_add,
        Real.log_pow, Real.log_pow, Nat.cast_sub hk_lt_m.le]
      congr 1; dsimp [binRate, z']; field_simp [hmr.ne']; ring
    have hch_lb : ((m : ℝ) + 1)⁻¹ * (2 : ℝ) ^ m * Real.exp (-((m : ℝ) * binRate z')) ≤
        (m.choose k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hbm (show 0 ≤ (2 : ℝ) ^ m by positivity)
      rw [show (2 : ℝ) ^ m * ((m.choose k : ℝ) * ((k : ℝ) / (m : ℝ)) ^ k *
          (((m - k : ℕ) : ℝ) / (m : ℝ)) ^ (m - k)) =
          (m.choose k : ℝ) * ((2 : ℝ) ^ m * (((k : ℝ) / (m : ℝ)) ^ k *
            (((m - k : ℕ) : ℝ) / (m : ℝ)) ^ (m - k))) by ring, hpow_eq] at hmul
      rw [one_div] at hmul
      calc
        ((m : ℝ) + 1)⁻¹ * (2 : ℝ) ^ m * Real.exp (-((m : ℝ) * binRate z')) =
            ((2 : ℝ) ^ m * ((m : ℝ) + 1)⁻¹) * Real.exp (-((m : ℝ) * binRate z')) := by ring
        _ ≤ ((m.choose k : ℝ) * Real.exp ((m : ℝ) * binRate z')) *
            Real.exp (-((m : ℝ) * binRate z')) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
        _ = (m.choose k : ℝ) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hexp_shift : Real.exp (-(2 * C_z)) * Real.exp (-((m : ℝ) * binRate z)) ≤
        Real.exp (-((m : ℝ) * binRate z')) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have := (le_div_iff₀ hmr).mp hI_diff
      nlinarith
    calc
      ((m : ℝ) + 1)⁻¹ * Real.exp (-(2 * C_z)) * (2 : ℝ) ^ m *
          Real.exp (-((m : ℝ) * binRate z)) =
          ((m : ℝ) + 1)⁻¹ * (2 : ℝ) ^ m *
            (Real.exp (-(2 * C_z)) * Real.exp (-((m : ℝ) * binRate z))) := by ring
      _ ≤ ((m : ℝ) + 1)⁻¹ * (2 : ℝ) ^ m * Real.exp (-((m : ℝ) * binRate z')) :=
        mul_le_mul_of_nonneg_left hexp_shift (by positivity)
      _ ≤ (m.choose k : ℝ) := hch_lb
      _ ≤ (D : ℝ) := by exact_mod_cast hD_ge_ch
  -- Joint Bernoulli weight on `(SX, SY)`.
  let W := Fin m → Bool
  let wt : (W → Bool) × (W → Bool) → ℝ := fun S => bernoulliWeight p S.1 * bernoulliWeight p S.2
  have hwt_nn : ∀ S, 0 ≤ wt S := fun S =>
    mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le S.1)
      (bernoulliWeight_nonneg hp0.le hp1.le S.2)
  have hwt_sum : ∑ S : (W → Bool) × (W → Bool), wt S = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [wt, ← Finset.mul_sum, sum_bernoulliWeight_eq_one, mul_one, sum_bernoulliWeight_eq_one]
  -- Bad event 1: `|X| + |Y| > 3 * exp(a * m)`.
  let sz : (W → Bool) → ℝ := fun S => ((Finset.univ.filter fun x => S x = true).card : ℝ)
  let badV : Finset ((W → Bool) × (W → Bool)) :=
    Finset.univ.filter fun S => 3 * Real.exp (a * (m : ℝ)) < sz S.1 + sz S.2
  have hside_bad : ∑ S ∈ Finset.univ.filter (fun S : W → Bool =>
      3 / 2 * Real.exp (a * (m : ℝ)) < sz S), bernoulliWeight p S < 1 / 8 := by
    have ⟨_, hvar⟩ := bernoulli_card_moments (α := W) p
    rw [hcardW, mul_comm p, h2mp] at hvar
    let B := Finset.univ.filter fun S : W → Bool => 3 / 2 * Real.exp (a * (m : ℝ)) < sz S
    have hch : (Real.exp (a * (m : ℝ)) / 2) ^ 2 * ∑ S ∈ B, bernoulliWeight p S ≤
        Real.exp (a * (m : ℝ)) := by
      rw [Finset.mul_sum]
      calc
        ∑ S ∈ B, (Real.exp (a * (m : ℝ)) / 2) ^ 2 * bernoulliWeight p S ≤
            ∑ S ∈ B, bernoulliWeight p S * (sz S - Real.exp (a * (m : ℝ))) ^ 2 := by
          apply Finset.sum_le_sum; intro S hS
          have hgt : 3 / 2 * Real.exp (a * (m : ℝ)) < sz S := (Finset.mem_filter.mp hS).2
          have hsq : (Real.exp (a * (m : ℝ)) / 2) ^ 2 ≤ (sz S - Real.exp (a * (m : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [heam_pos]) (by linarith only [hgt]) 2
          rw [mul_comm (bernoulliWeight p S)]
          exact mul_le_mul_of_nonneg_right hsq (bernoulliWeight_nonneg hp0.le hp1.le S)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun S =>
          mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le S) (sq_nonneg _)
        _ ≤ Real.exp (a * (m : ℝ)) := hvar
    have hpos2 : 0 < (Real.exp (a * (m : ℝ)) / 2) ^ 2 := sq_pos_of_pos (by linarith only [heam_pos])
    have hsum_le : ∑ S ∈ B, bernoulliWeight p S ≤
        Real.exp (a * (m : ℝ)) / (Real.exp (a * (m : ℝ)) / 2) ^ 2 :=
      (le_div_iff₀' hpos2).mpr hch
    have hsimp : Real.exp (a * (m : ℝ)) / (Real.exp (a * (m : ℝ)) / 2) ^ 2 =
        4 / Real.exp (a * (m : ℝ)) := by field_simp [heam_pos.ne']; ring
    have hlt : 4 / Real.exp (a * (m : ℝ)) < 1 / 8 := by
      rw [div_lt_div_iff₀ heam_pos (by norm_num)]; linarith only [heam_gt]
    linarith only [hsum_le, hsimp, hlt]
  have hbadV : ∑ S ∈ badV, wt S < 1 / 4 := by
    let B := Finset.univ.filter fun S : W → Bool => 3 / 2 * Real.exp (a * (m : ℝ)) < sz S
    calc
      ∑ S ∈ badV, wt S ≤ ∑ S : (W → Bool) × (W → Bool),
          ((if S.1 ∈ B then wt S else 0) + (if S.2 ∈ B then wt S else 0)) := by
        rw [Finset.sum_filter]
        apply Finset.sum_le_sum; intro S _
        by_cases h1 : 3 * Real.exp (a * (m : ℝ)) < sz S.1 + sz S.2
        · simp only [h1, ↓reduceIte]
          by_cases h2 : S.1 ∈ B
          · by_cases h3 : S.2 ∈ B
            · simp only [h2, h3, ite_true]; linarith only [hwt_nn S]
            · simp only [h2, h3, ite_true, ite_false, add_zero]; exact le_rfl
          · by_cases h3 : S.2 ∈ B
            · simp only [h2, h3, ite_false, ite_true, zero_add]; exact le_rfl
            · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h2 h3
              linarith only [h1, h2, h3]
        · simp only [h1, ↓reduceIte]
          exact add_nonneg (by split_ifs <;> [exact hwt_nn S; exact le_rfl])
            (by split_ifs <;> [exact hwt_nn S; exact le_rfl])
      _ = (∑ S₁ ∈ B, bernoulliWeight p S₁) + (∑ S₂ ∈ B, bernoulliWeight p S₂) := by
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hB_rw : ∑ S₁ : W → Bool, (if S₁ ∈ B then bernoulliWeight p S₁ else 0) =
            ∑ S₁ ∈ B, bernoulliWeight p S₁ := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        congr 1
        · rw [← hB_rw]; apply Finset.sum_congr rfl; intro S₁ _
          by_cases h : S₁ ∈ B
          · rw [ite_eq_left h]
            simp only [h, ↓reduceIte, wt]; rw [← Finset.mul_sum, sum_bernoulliWeight_eq_one, mul_one]
          · simp only [h, ↓reduceIte, Finset.sum_const_zero]
        · rw [Finset.sum_comm, ← hB_rw]; apply Finset.sum_congr rfl; intro S₂ _
          by_cases h : S₂ ∈ B
          · rw [ite_eq_left h]
            simp only [h, ↓reduceIte, wt]; rw [← Finset.sum_mul, sum_bernoulliWeight_eq_one, one_mul]
          · simp only [h, ↓reduceIte, Finset.sum_const_zero]
      _ < 1 / 4 := by linarith only [hside_bad]
  -- Bad event 2: edge count `< exp((2 a - I(z) - δ_gap) * m)`.
  let ec : (W → Bool) × (W → Bool) → ℝ := fun S =>
    ∑ x : W, ∑ y : W, if hammingAdj z x y ∧ S.1 x = true ∧ S.2 y = true then (1 : ℝ) else 0
  let μE : ℝ := p ^ 2 * (2 : ℝ) ^ m * (D : ℝ)
  have hμE_half : Real.exp ((2 * a - binRate z - δ_gap) * (m : ℝ)) ≤ μE / 2 := by
    have hgap := hm₂ m hm_2
    have hfac : (1 : ℝ) ≤ ((2 * ((m : ℝ) + 1))⁻¹ * Real.exp (-(2 * C_z))) *
        Real.exp (δ_gap * (m : ℝ)) := by
      have hm1p : 0 < (m : ℝ) + 1 := by positivity
      have hec : 0 < Real.exp (2 * C_z) := Real.exp_pos _
      rw [Real.exp_neg]
      have h1 : 2 * Real.exp (2 * C_z) * ((m : ℝ) + 1) < Real.exp (δ_gap * (m : ℝ)) := by
        simpa using hgap
      have hden_pos : 0 < 2 * ((m : ℝ) + 1) * Real.exp (2 * C_z) := by positivity
      rw [← mul_inv, mul_comm _ (Real.exp _), ← div_eq_mul_inv, one_le_div hden_pos]
      linarith only [h1, show 2 * ((m : ℝ) + 1) * Real.exp (2 * C_z) =
        2 * Real.exp (2 * C_z) * ((m : ℝ) + 1) by ring]
    have hμE_eq : μE = Real.exp (2 * a * (m : ℝ)) * ((D : ℝ) / (2 : ℝ) ^ m) := by
      dsimp only [μE]
      have hsq : p ^ 2 * ((2 : ℝ) ^ m) ^ 2 = Real.exp (2 * a * (m : ℝ)) := by
        rw [← mul_pow, mul_comm p, h2mp, ← Real.exp_nat_mul]; congr 1; ring
      have h2p : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rw [← hsq]; field_simp [h2p.ne']
    have hD_rat : ((m : ℝ) + 1)⁻¹ * Real.exp (-(2 * C_z)) *
        Real.exp (-((m : ℝ) * binRate z)) ≤ (D : ℝ) / (2 : ℝ) ^ m := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
      linarith only [hD_lb]
    calc
      Real.exp ((2 * a - binRate z - δ_gap) * (m : ℝ)) =
          Real.exp (2 * a * (m : ℝ)) * Real.exp (-((m : ℝ) * binRate z)) *
            Real.exp (-(δ_gap * (m : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * a * (m : ℝ)) * Real.exp (-((m : ℝ) * binRate z)) *
            ((2 * ((m : ℝ) + 1))⁻¹ * Real.exp (-(2 * C_z))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hpos_e : 0 < Real.exp (δ_gap * (m : ℝ)) := Real.exp_pos _
        rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hpos_e]
        linarith only [hfac]
      _ ≤ μE / 2 := by
        rw [hμE_eq]
        have hhalf : Real.exp (-((m : ℝ) * binRate z)) *
            ((2 * ((m : ℝ) + 1))⁻¹ * Real.exp (-(2 * C_z))) =
            (((m : ℝ) + 1)⁻¹ * Real.exp (-(2 * C_z)) *
              Real.exp (-((m : ℝ) * binRate z))) / 2 := by
          rw [mul_inv]; ring
        rw [mul_assoc, hhalf, mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (by linarith only [hD_rat]) (Real.exp_pos _).le
  have hμE_gt : 64 < μE := by
    have h := hm₃ m hm_3; simp only [pow_zero, mul_one] at h; linarith only [h, hμE_half]
  have hμE_pos : 0 < μE := by linarith only [hμE_gt]
  have hec_var : ∑ S : (W → Bool) × (W → Bool), wt S * (ec S - μE) ^ 2 ≤
      μE + 2 * μE ^ 2 / Real.exp (a * (m : ℝ)) := by
    have ⟨_, hv⟩ := hamming_edge_moments (m := m) (D := D) (z := z) hp0 hp1 rfl
    dsimp only at hv; rw [h2mp] at hv; exact hv
  let badE : Finset ((W → Bool) × (W → Bool)) := Finset.univ.filter fun S => ec S < μE / 2
  have hch_badE : ∀ S ∈ badE, (μE / 2) ^ 2 ≤ (ec S - μE) ^ 2 := fun S hS => by
    have hlt : ec S < μE / 2 := (Finset.mem_filter.mp hS).2
    have hsq := pow_le_pow_left₀ (show 0 ≤ μE / 2 by linarith only [hμE_pos])
      (show μE / 2 ≤ μE - ec S by linarith only [hlt]) 2
    linarith only [hsq, show (ec S - μE) ^ 2 = (μE - ec S) ^ 2 by ring]
  have hbadE : ∑ S ∈ badE, wt S < 1 / 4 := by
    have hch : (μE / 2) ^ 2 * ∑ S ∈ badE, wt S ≤ μE + 2 * μE ^ 2 / Real.exp (a * (m : ℝ)) := by
      rw [Finset.mul_sum]
      calc
        ∑ S ∈ badE, (μE / 2) ^ 2 * wt S ≤ ∑ S ∈ badE, wt S * (ec S - μE) ^ 2 := by
          apply Finset.sum_le_sum; intro S hS
          rw [mul_comm (wt S)]
          exact mul_le_mul_of_nonneg_right (hch_badE S hS) (hwt_nn S)
        _ ≤ ∑ S, wt S * (ec S - μE) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S => mul_nonneg (hwt_nn S) (sq_nonneg _)
        _ ≤ _ := hec_var
    have hdiv1 : μE < (μE / 2) ^ 2 / 8 := by nlinarith only [hμE_gt, hμE_pos]
    have hdiv2 : 2 * μE ^ 2 / Real.exp (a * (m : ℝ)) < (μE / 2) ^ 2 / 8 := by
      rw [div_lt_iff₀ heam_pos]
      have hsp := sq_pos_of_pos hμE_pos
      have hm := mul_lt_mul_of_pos_left heam_gt hsp
      linarith only [hm, show (μE / 2) ^ 2 / 8 * Real.exp (a * (m : ℝ)) =
        (μE ^ 2 * Real.exp (a * (m : ℝ))) / 32 by ring]
    have hpos_q : 0 < (μE / 2) ^ 2 := sq_pos_of_pos (by linarith only [hμE_pos])
    have hlt_tot : (μE / 2) ^ 2 * ∑ S ∈ badE, wt S < (μE / 2) ^ 2 * (1 / 4) := by
      linarith only [hch, hdiv1, hdiv2]
    exact lt_of_mul_lt_mul_left hlt_tot hpos_q.le
  -- Bad event 3: failure of `(G4)`.
  let g4Fail (ℓ : ℕ) (S : (W → Bool) × (W → Bool)) : Prop :=
    ∃ v : Fin ℓ → ({ x : W // S.1 x = true } ⊕ { y : W // S.2 y = true }),
      Function.Injective v ∧
      shannonEntropy (empLaw (fun c (j : Fin ℓ) => Sum.elim Subtype.val Subtype.val (v j) c)) <
        (Real.log 2 - a - η) * (ℓ : ℝ)
  have hg4_ell : ∀ ℓ ∈ Finset.Icc 1 ℓ_max,
      ∑ S ∈ Finset.univ.filter (g4Fail ℓ), wt S ≤
        (2 : ℝ) ^ ℓ_max * ((m : ℝ) + 1) ^ (2 ^ ℓ_max) * Real.exp (-(η * (m : ℝ))) := fun ℓ hℓ => by
    obtain ⟨hℓ1, hℓm⟩ := Finset.mem_Icc.mp hℓ
    convert hamming_g4_fail_le (a := a) hm_ge1 hℓ1 hℓm hη0 hp0 hp1 rfl using 1
  let badG_pred (S : (W → Bool) × (W → Bool)) : Prop := ∃ ℓ ∈ Finset.Icc 1 ℓ_max, g4Fail ℓ S
  let badG := Finset.univ.filter badG_pred
  have hbadG : ∑ S ∈ badG, wt S < 1 / 4 := by
    calc
      ∑ S ∈ badG, wt S ≤ ∑ ℓ ∈ Finset.Icc 1 ℓ_max, ∑ S ∈ Finset.univ.filter (g4Fail ℓ), wt S := by
        rw [show ∑ S ∈ badG, wt S = ∑ S, if S ∈ badG then wt S else 0 by rw [Finset.sum_ite_mem, Finset.univ_inter]]
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
        apply Finset.sum_le_sum; intro S _
        have hnn : ∀ j ∈ Finset.Icc 1 ℓ_max, 0 ≤ if g4Fail j S then wt S else 0 := fun j _ => by
          by_cases hj : g4Fail j S
          · rw [ite_eq_left hj]; exact hwt_nn S
          · rw [ite_eq_right hj]
        by_cases h : S ∈ badG
        · rw [ite_eq_left h]
          obtain ⟨ℓ, hℓ, hf⟩ := (Finset.mem_filter.mp h).2
          exact (ite_eq_left hf).symm.trans_le
            (Finset.single_le_sum (f := fun j => if g4Fail j S then wt S else 0) hnn hℓ)
        · rw [ite_eq_right h]; exact Finset.sum_nonneg hnn
      _ ≤ (ℓ_max : ℝ) * ((2 : ℝ) ^ ℓ_max * ((m : ℝ) + 1) ^ (2 ^ ℓ_max) *
            Real.exp (-(η * (m : ℝ)))) := by
        calc
          _ ≤ ∑ _ℓ ∈ Finset.Icc 1 ℓ_max, ((2 : ℝ) ^ ℓ_max * ((m : ℝ) + 1) ^ (2 ^ ℓ_max) *
                Real.exp (-(η * (m : ℝ)))) := Finset.sum_le_sum hg4_ell
          _ = _ := by simp [Nat.card_Icc]
      _ < 1 / 4 := by
        have h4 := hm₄ m hm_4
        rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        linarith only [h4, show (ℓ_max : ℝ) * ((2 : ℝ) ^ ℓ_max * ((m : ℝ) + 1) ^ (2 ^ ℓ_max)) =
          (4 * (ℓ_max : ℝ) * (2 : ℝ) ^ ℓ_max * ((m : ℝ) + 1) ^ (2 ^ ℓ_max)) / 4 by ring]
  -- Union bound: find a good `(SX, SY)`.
  have hex : ∃ S : (W → Bool) × (W → Bool), S ∉ badV ∧ S ∉ badE ∧ S ∉ badG := by
    by_contra hall
    push Not at hall
    have hcov : (1 : ℝ) ≤ (∑ S ∈ badV, wt S) + (∑ S ∈ badE, wt S) + (∑ S ∈ badG, wt S) := by
      have hrv : ∀ B : Finset ((W → Bool) × (W → Bool)), ∑ S ∈ B, wt S = ∑ S, if S ∈ B then wt S else 0 :=
        fun B => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [← hwt_sum, hrv badV, hrv badE, hrv badG, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum; intro S _
      have hn := hwt_nn S
      by_cases h1 : S ∈ badV
      · rw [ite_eq_left h1]; split_ifs <;> linarith only [hn]
      · by_cases h2 : S ∈ badE
        · rw [ite_eq_left h2]; split_ifs <;> linarith only [hn]
        · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (hall S h1 h2)]; linarith only [hn]
    linarith only [hcov, hbadV, hbadE, hbadG]
  obtain ⟨⟨SX, SY⟩, hV, hE, hG⟩ := hex
  refine ⟨SX, SY, ?_, ?_, ?_⟩
  · simp only [badV, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, sz] at hV
    simpa [Fintype.card_subtype] using hV
  · simp only [badE, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hE
    have hec_eq : ((hammingGraph z SX SY).edgeCount : ℝ) = ec (SX, SY) := by
      dsimp only [BipGraph.edgeCount, hammingGraph, ec]
      rw [Set.ncard_eq_toFinset_card']
      have hcard : { p : { x : W // SX x = true } × { y : W // SY y = true } |
          hammingAdj z p.1.1 p.2.1 }.toFinset.card =
          (Finset.univ.filter fun q : W × W =>
            hammingAdj z q.1 q.2 ∧ SX q.1 = true ∧ SY q.2 = true).card := by
        apply Finset.card_bij (fun p _ => (p.1.1, p.2.1))
        · intro p hp; simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hp
          simp [hp, p.1.2, p.2.2]
        · intro p₁ _ p₂ _ h
          exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          exact ⟨(⟨q.1, hq.2.1⟩, ⟨q.2, hq.2.2⟩), by simp [hq.1], rfl⟩
      rw [hcard, ← Finset.sum_boole (R := ℝ) (s := (Finset.univ : Finset (W × W)))
        (p := fun q => hammingAdj z q.1 q.2 ∧ SX q.1 = true ∧ SY q.2 = true), Fintype.sum_prod_type]
    linarith only [hE, hec_eq, hμE_half]
  · intro ℓ hℓ v hv
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
    · have hz_ent : shannonEntropy (empLaw (fun c (j : Fin 0) =>
          Sum.elim Subtype.val Subtype.val (v j) c)) = 0 := by
        dsimp only [shannonEntropy]
        rw [show (Finset.univ : Finset (Fin 0 → Bool)) = {fun _ => false} by
          ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim f _,
          Finset.sum_singleton]
        have h1 : empLaw (fun c (j : Fin 0) =>
            Sum.elim Subtype.val Subtype.val (v j) c) (fun _ => false) = 1 := by
          dsimp only [empLaw]
          rw [show (Finset.univ.filter fun c : Fin m =>
              (fun j : Fin 0 => Sum.elim Subtype.val Subtype.val (v j) c) = fun _ => false) =
              Finset.univ by ext c; simp [Subsingleton.elim _ (fun _ : Fin 0 => false)],
            Finset.card_univ, Fintype.card_fin, div_self hmr.ne']
        simp [h1]
      rw [hz_ent]; simp
    · simp only [badG, badG_pred, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hG
      have hnf := hG ℓ (Finset.mem_Icc.mpr ⟨hℓpos, hℓ⟩)
      dsimp [g4Fail] at hnf; push Not at hnf
      exact hnf v hv

/-- Deduce `ex(n, H) ≥ c₀ * n^(2 - α)` once `H` avoids every good Hamming host. -/
private lemma extremalNumber_ge_of_no_hamming_copy {V : Type*} [Fintype V]
    (H : SimpleGraph V) (hnoiso : ∀ v : V, ∃ w : V, H.Adj v w) {α z a δ_gap : ℝ}
    (ha0 : 0 < a) (hα1 : α < 1) (hgap : binRate z + δ_gap < α * a)
    {m₀ : ℕ} (hm₀ : 1 ≤ m₀)
    (hhost : ∀ m : ℕ, m₀ ≤ m → ∃ SX SY : (Fin m → Bool) → Bool,
      ((Fintype.card { x : Fin m → Bool // SX x = true } : ℝ) +
        (Fintype.card { y : Fin m → Bool // SY y = true } : ℝ) ≤ 3 * Real.exp (a * (m : ℝ))) ∧
      Real.exp ((2 * a - binRate z - δ_gap) * (m : ℝ)) ≤
        ((hammingGraph z SX SY).edgeCount : ℝ) ∧
      IsHFree H (hammingGraph z SX SY).toSimpleGraph) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c₀ * (n : ℝ) ^ (2 - α) ≤ (extremalNumber n H : ℝ) := by
  classical
  let c₀ : ℝ := (Real.exp (-a) / 3) ^ (2 - α)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  let N₀ : ℕ := Nat.ceil (3 * Real.exp (a * ((m₀ : ℝ) + 1))) + 1
  refine ⟨c₀, hc₀, N₀, fun n hn => ?_⟩
  have hn_big : 3 * Real.exp (a * ((m₀ : ℝ) + 1)) < (n : ℝ) := by
    have h1 := Nat.le_ceil (3 * Real.exp (a * ((m₀ : ℝ) + 1)))
    have hn' : Nat.ceil (3 * Real.exp (a * ((m₀ : ℝ) + 1))) + 1 ≤ n := hn
    have h2 : (Nat.ceil (3 * Real.exp (a * ((m₀ : ℝ) + 1))) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast hn'
    linarith only [h1, h2]
  have hn3_pos : 0 < (n : ℝ) / 3 := by linarith only [hn_big, Real.exp_pos (a * ((m₀ : ℝ) + 1))]
  have hlog_ge : (m₀ : ℝ) + 1 ≤ Real.log ((n : ℝ) / 3) / a := by
    rw [le_div_iff₀ ha0, mul_comm, Real.le_log_iff_exp_le hn3_pos]; linarith only [hn_big]
  let m : ℕ := Nat.floor (Real.log ((n : ℝ) / 3) / a)
  have hm_ge : m₀ ≤ m := by
    have h1 : m₀ + 1 ≤ m := Nat.le_floor (by push_cast; exact hlog_ge)
    omega
  have ham_le : a * (m : ℝ) ≤ Real.log ((n : ℝ) / 3) := by
    have h0 : 0 ≤ Real.log ((n : ℝ) / 3) / a := le_trans (by positivity) hlog_ge
    have := (le_div_iff₀ ha0).mp (Nat.floor_le h0)
    linarith only [this, mul_comm a (m : ℝ)]
  have ham_gt : Real.log ((n : ℝ) / 3) - a < a * (m : ℝ) := by
    have := (div_lt_iff₀ ha0).mp (Nat.lt_floor_add_one (Real.log ((n : ℝ) / 3) / a))
    dsimp [m]; linarith only [this, mul_comm a (m : ℝ)]
  obtain ⟨SX, SY, hV, hE, hfree⟩ := hhost m hm_ge
  let U := { x : Fin m → Bool // SX x = true } ⊕ { y : Fin m → Bool // SY y = true }
  have hcardU : Fintype.card U ≤ n := by
    have h1 : (Fintype.card U : ℝ) ≤ 3 * Real.exp (a * (m : ℝ)) := by
      simpa [U, Fintype.card_sum] using hV
    have h2 : 3 * Real.exp (a * (m : ℝ)) ≤ (n : ℝ) := by
      have := (Real.le_log_iff_exp_le hn3_pos).mp ham_le; linarith only [this]
    exact_mod_cast h1.trans h2
  let ι : U ↪ Fin n := (Fintype.equivFin U).toEmbedding.trans (Fin.castLEEmb hcardU)
  let G : SimpleGraph (Fin n) := (hammingGraph z SX SY).toSimpleGraph.map ι
  have hGfree : IsHFree H G := by
    refine ⟨fun φ => hfree.elim ?_⟩
    have hin : ∀ v : V, ∃ u : U, ι u = φ.toHom v := fun v => by
      obtain ⟨w, hvw⟩ := hnoiso v
      obtain ⟨_, u₁, u₂, _, hu₁, _⟩ := φ.toHom.map_rel hvw
      exact ⟨u₁, hu₁⟩
    refine ⟨⟨fun v => Classical.choose (hin v), ?_⟩, ?_⟩
    · intro v₁ v₂ h12
      obtain ⟨_, u₁, u₂, hu12, e₁, e₂⟩ := φ.toHom.map_rel h12
      have c₁ : Classical.choose (hin v₁) = u₁ :=
        ι.injective ((Classical.choose_spec (hin v₁)).trans e₁.symm)
      have c₂ : Classical.choose (hin v₂) = u₂ :=
        ι.injective ((Classical.choose_spec (hin v₂)).trans e₂.symm)
      rwa [c₁, c₂]
    · intro v₁ v₂ heq
      apply φ.injective
      rw [← Classical.choose_spec (hin v₁), ← Classical.choose_spec (hin v₂)]
      exact congrArg ι heq
  have hGedges : (hammingGraph z SX SY).edgeCount ≤ G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card', BipGraph.edgeCount, Set.ncard_eq_toFinset_card']
    apply Finset.card_le_card_of_injOn (fun p => s(ι (Sum.inl p.1), ι (Sum.inr p.2)))
    · intro p hp
      rw [Finset.mem_coe, Set.mem_toFinset] at hp ⊢
      exact ⟨fun h => by exact absurd (ι.injective h) (by simp), Sum.inl p.1, Sum.inr p.2, hp, rfl, rfl⟩
    · intro p₁ _ p₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
      · have e1 := ι.injective h1; have e2 := ι.injective h2
        exact Prod.ext (Sum.inl.inj e1) (Sum.inr.inj e2)
      · exact absurd (ι.injective h1) (by simp)
  have hbdd : BddAbove { k : ℕ | ∃ G' : SimpleGraph (Fin n), IsHFree H G' ∧ G'.edgeSet.ncard = k } := by
    refine ⟨Fintype.card (Sym2 (Fin n)), ?_⟩
    rintro k ⟨G', _, rfl⟩
    rw [Set.ncard_eq_toFinset_card']
    exact Finset.card_le_univ _
  have hex_ge : (hammingGraph z SX SY).edgeCount ≤ extremalNumber n H :=
    hGedges.trans (le_csSup hbdd ⟨G, hGfree, rfl⟩)
  have hexp_ge1 : 1 ≤ Real.exp (a * (m : ℝ)) := Real.one_le_exp (by positivity)
  have hexp_lb : Real.exp (-a) / 3 * (n : ℝ) ≤ Real.exp (a * (m : ℝ)) := by
    have h1 := Real.exp_le_exp.mpr ham_gt.le
    rw [Real.exp_sub, Real.exp_log hn3_pos] at h1
    rw [Real.exp_neg, show (Real.exp a)⁻¹ / 3 * (n : ℝ) = (n : ℝ) / 3 / Real.exp a by ring]
    exact h1
  have hβ_ge : 2 - α ≤ (2 * a - binRate z - δ_gap) / a := by
    rw [le_div_iff₀ ha0]; linarith
  calc
    c₀ * (n : ℝ) ^ (2 - α) = (Real.exp (-a) / 3 * (n : ℝ)) ^ (2 - α) := by
      dsimp [c₀]; rw [Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ Real.exp (a * (m : ℝ)) ^ (2 - α) :=
      Real.rpow_le_rpow (by positivity) hexp_lb (by linarith)
    _ ≤ Real.exp (a * (m : ℝ)) ^ ((2 * a - binRate z - δ_gap) / a) :=
      Real.rpow_le_rpow_of_exponent_le hexp_ge1 hβ_ge
    _ = Real.exp ((2 * a - binRate z - δ_gap) * (m : ℝ)) := by
      rw [← Real.exp_mul]; congr 1; field_simp [ha0.ne']
    _ ≤ ((hammingGraph z SX SY).edgeCount : ℝ) := hE
    _ ≤ (extremalNumber n H : ℝ) := by exact_mod_cast hex_ge

end HammingHost


/-! ### Part 3: Fractional-moment partition function & bounds (§4.3–4.4) -/

section PartitionFunction

/-- Parent assigned to child `j` at slot `t` under permutation `π` of `(r + l) * L₀` slots. -/
private def slotParent (r l L₀ L₁ : ℕ) (hL : r * L₁ ≤ (r + l) * L₀) (_hrl : 1 ≤ r + l)
    (π : Equiv.Perm (Fin ((r + l) * L₀))) (j : Fin L₁) (t : Fin r) : Fin L₀ :=
  ⟨(π ⟨r * j.val + t.val, by
      have : r * j.val + t.val < r * L₁ := by
        calc r * j.val + t.val < r * j.val + r := Nat.add_lt_add_left t.isLt _
          _ = r * (j.val + 1) := by ring
          _ ≤ r * L₁ := Nat.mul_le_mul_left r j.isLt
      omega⟩).val / (r + l),
    Nat.div_lt_of_lt_mul (by
      have := (π ⟨r * j.val + t.val, by
        have : r * j.val + t.val < r * L₁ := by
          calc r * j.val + t.val < r * j.val + r := Nat.add_lt_add_left t.isLt _
            _ = r * (j.val + 1) := by ring
            _ ≤ r * L₁ := Nat.mul_le_mul_left r j.isLt
        omega⟩).isLt
      exact this)⟩

/-- Layer-pair interaction energy `E_i(x, y)`. -/
private def layerEnergy (r l : ℕ) (h : ℝ) (L₀ L₁ : ℕ) (hL : r * L₁ ≤ (r + l) * L₀)
    (hrl : 1 ≤ r + l) (π : Equiv.Perm (Fin ((r + l) * L₀)))
    (x : Fin L₀ → Bool) (y : Fin L₁ → Bool) : ℝ :=
  h / (r : ℝ) * ∑ j : Fin L₁, degSign (y j) *
    ∑ t : Fin r, degSign (x (slotParent r l L₀ L₁ hL hrl π j t))

/-- Slot permutation tuple for `k` consecutive layer pairs. -/
private abbrev SlotCfg (r l k : ℕ) (sz : Fin (k + 1) → ℕ) :=
  (i : Fin k) → Equiv.Perm (Fin ((r + l) * sz i.castSucc))

/-- Sign assignment across `k + 1` layers. -/
private abbrev LayerSigns (k : ℕ) (sz : Fin (k + 1) → ℕ) :=
  (i : Fin (k + 1)) → Fin (sz i) → Bool

/-- Recursive partition function `Z` indexed by the number `k` of remaining layer pairs. -/
private def layerZ (r l : ℕ) (h θ : ℝ) (hrl : 1 ≤ r + l) :
    (k : ℕ) → (sz : Fin (k + 1) → ℕ) →
    (∀ i : Fin k, r * sz i.succ ≤ (r + l) * sz i.castSucc) →
    SlotCfg r l k sz → (Fin (sz 0) → Bool) → ℝ
  | 0, _, _, _, _ => 1
  | k + 1, sz, hsz, π, x =>
      (2 : ℝ)⁻¹ ^ sz 1 * ∑ y : Fin (sz 1) → Bool,
        Real.exp (layerEnergy r l h (sz 0) (sz 1) (hsz 0) hrl (π 0) x y) *
          (layerZ r l h θ hrl k (fun i => sz i.succ) (fun i => hsz i.succ)
            (fun i => π i.succ) y) ^ θ

private lemma layerZ_pos (r l : ℕ) (h θ : ℝ) (hrl : 1 ≤ r + l) :
    ∀ (k : ℕ) (sz : Fin (k + 1) → ℕ)
      (hsz : ∀ i : Fin k, r * sz i.succ ≤ (r + l) * sz i.castSucc)
      (π : SlotCfg r l k sz) (x : Fin (sz 0) → Bool),
      0 < layerZ r l h θ hrl k sz hsz π x
  | 0, _, _, _, _ => by simp [layerZ]
  | k + 1, sz, hsz, π, x => by
    dsimp [layerZ]
    apply mul_pos (by positivity)
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro y _
    exact mul_pos (Real.exp_pos _)
      (Real.rpow_pos_of_pos (layerZ_pos r l h θ hrl k (fun i => sz i.succ)
        (fun i => hsz i.succ) (fun i => π i.succ) y) θ)

/-- Root partition function `Z_0 = E_x[Z_1(x)^θ]`. -/
private def rootZ (r l : ℕ) (h θ : ℝ) (hrl : 1 ≤ r + l)
    (d : ℕ) (sz : Fin (d + 1) → ℕ)
    (hsz : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc)
    (π : SlotCfg r l d sz) : ℝ :=
  (2 : ℝ)⁻¹ ^ sz 0 * ∑ x : Fin (sz 0) → Bool, (layerZ r l h θ hrl d sz hsz π x) ^ θ

private lemma rootZ_pos (r l : ℕ) (h θ : ℝ) (hrl : 1 ≤ r + l)
    (d : ℕ) (sz : Fin (d + 1) → ℕ)
    (hsz : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc)
    (π : SlotCfg r l d sz) : 0 < rootZ r l h θ hrl d sz hsz π := by
  dsimp [rootZ]
  exact mul_pos (by positivity)
    (Finset.sum_pos (fun x _ => Real.rpow_pos_of_pos (layerZ_pos _ _ _ _ _ _ _ _ _ x) θ)
      Finset.univ_nonempty)

/-- Splitting `LayerSigns (k + 1) sz` into head layer and tail layers. -/
private def splitSignsEquiv {k : ℕ} {sz : Fin (k + 2) → ℕ} :
    LayerSigns (k + 1) sz ≃ (Fin (sz 0) → Bool) × LayerSigns k (fun i => sz i.succ) :=
  Fin.consEquiv (fun i : Fin (k + 2) => Fin (sz i) → Bool) |>.symm

/-- Splitting `SlotCfg r l (k + 1) sz` into first permutation and tail permutations. -/
private def splitCfgEquiv {r l k : ℕ} {sz : Fin (k + 2) → ℕ} :
    SlotCfg r l (k + 1) sz ≃
      Equiv.Perm (Fin ((r + l) * sz 0)) × SlotCfg r l k (fun i => sz i.succ) :=
  Fin.consEquiv (fun i : Fin (k + 1) => Equiv.Perm (Fin ((r + l) * sz i.castSucc))) |>.symm

/-- Prefix marginal entropy `H(X^0, ..., X^t)` of a joint distribution `P` on `LayerSigns k sz`. -/
private def prefEntropy {k : ℕ} {sz : Fin (k + 1) → ℕ}
    (P : LayerSigns k sz → ℝ) (t : Fin (k + 1)) : ℝ :=
  shannonEntropy (fun pref : (j : Fin (t.val + 1)) → Fin (sz ⟨j.val, by omega⟩) → Bool =>
    ∑ X ∈ Finset.univ.filter (fun X : LayerSigns k sz =>
      (fun j : Fin (t.val + 1) => X ⟨j.val, by omega⟩) = pref), P X)

/-- Head marginal on layer `0`. -/
private def headMarg {k : ℕ} {sz : Fin (k + 1) → ℕ}
    (P : LayerSigns k sz → ℝ) (x : Fin (sz 0) → Bool) : ℝ :=
  ∑ X ∈ Finset.univ.filter (fun X : LayerSigns k sz => X 0 = x), P X

private lemma shannonEntropy_headMarg_eq_pref0 {k : ℕ} {sz : Fin (k + 1) → ℕ}
    (P : LayerSigns k sz → ℝ) :
    shannonEntropy (headMarg P) = prefEntropy P 0 := by
  let e : (Fin (sz 0) → Bool) ≃ ((j : Fin 1) → Fin (sz ⟨j.val, by omega⟩) → Bool) :=
    { toFun := fun x j => cast (by
        have hj : (⟨j.val, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
        rw [hj]) x
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun ⟨j, hj⟩ => by
        obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; rfl }
  rw [← shannonEntropy_congr e]; dsimp only [prefEntropy, headMarg]
  refine congrArg shannonEntropy (funext fun pr => ?_)
  refine congrArg (fun s : Finset (LayerSigns k sz) => ∑ X ∈ s, P X) ?_
  ext X
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => funext fun ⟨j, hj⟩ => by obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; exact h,
    fun h => congrFun h 0⟩

/-- Induction step for the Gibbs/KL lower bound `(G5)`. -/
private lemma sum_headMarg_log_layerZ_ge (r l : ℕ) (h θ : ℝ) (hθ0 : 0 ≤ θ) (hrl : 1 ≤ r + l) :
    ∀ (k : ℕ) (sz : Fin (k + 1) → ℕ)
      (hsz : ∀ i : Fin k, r * sz i.succ ≤ (r + l) * sz i.castSucc)
      (π : SlotCfg r l k sz) (P : LayerSigns k sz → ℝ),
      IsProbDist P →
      (∑ i : Fin k, θ ^ i.val * ∑ X : LayerSigns k sz,
          P X * layerEnergy r l h (sz i.castSucc) (sz i.succ) (hsz i) hrl
            (π i) (X i.castSucc) (X i.succ)) -
        (∑ i : Fin k, θ ^ i.val * ((sz i.succ : ℝ) * Real.log 2 -
          (prefEntropy P i.succ - prefEntropy P i.castSucc))) ≤
      ∑ x : Fin (sz 0) → Bool, headMarg P x * Real.log (layerZ r l h θ hrl k sz hsz π x)
  | 0, _, _, _, _, _ => by simp [layerZ]
  | k + 1, sz, hsz, π, P, hP => by
    let sz' : Fin (k + 1) → ℕ := fun i => sz i.succ
    let π' : SlotCfg r l k sz' := fun i => π i.succ
    let hsz' : ∀ i : Fin k, r * sz' i.succ ≤ (r + l) * sz' i.castSucc := fun i => hsz i.succ
    let Q : (Fin (sz 0) → Bool) × LayerSigns k sz' → ℝ := fun p => P (splitSignsEquiv.symm p)
    have hQ : IsProbDist Q := ⟨fun p => hP.1 _, by
      rw [← hP.2]; exact Equiv.sum_comp splitSignsEquiv.symm P⟩
    let P0 : (Fin (sz 0) → Bool) → ℝ := fun x => ∑ Y : LayerSigns k sz', Q (x, Y)
    have hP0_eq : ∀ x, headMarg P x = P0 x := fun x => by
      dsimp only [headMarg, P0, Q]
      rw [Finset.sum_filter, ← Equiv.sum_comp splitSignsEquiv.symm, Fintype.sum_prod_type]
      have h0 : ∀ x' Y, splitSignsEquiv.symm (x', Y) 0 = x' := fun x' Y =>
        Fin.cons_zero (α := fun i : Fin (k + 2) => Fin (sz i) → Bool) x' Y
      simp_rw [h0]
      rw [show (∑ x' : Fin (sz 0) → Bool, ∑ Y : LayerSigns k sz',
          if x' = x then P (splitSignsEquiv.symm (x', Y)) else 0) =
        ∑ x' : Fin (sz 0) → Bool, if x' = x then
          ∑ Y : LayerSigns k sz', P (splitSignsEquiv.symm (x', Y)) else 0 from
        Finset.sum_congr rfl fun x' _ => by by_cases h : x' = x <;> simp [h]]
      simp [Finset.sum_ite_eq']
    have hP0_nn : ∀ x, 0 ≤ P0 x := fun x => Finset.sum_nonneg fun Y _ => hQ.1 (x, Y)
    let condP : (Fin (sz 0) → Bool) → LayerSigns k sz' → ℝ := fun x Y => Q (x, Y) / P0 x
    have hcond_prob : ∀ x, 0 < P0 x → IsProbDist (condP x) := fun x hx =>
      ⟨fun Y => div_nonneg (hQ.1 (x, Y)) hx.le, by
        dsimp [condP]; rw [← Finset.sum_div, div_self hx.ne']⟩
    -- Gibbs step for each `x` with `P0 x > 0`.
    have hgibbs : ∀ x : Fin (sz 0) → Bool,
        (∑ Y : LayerSigns k sz', Q (x, Y) * layerEnergy r l h (sz 0) (sz 1) (hsz 0) hrl (π 0) x (Y 0)) +
          θ * (∑ y : Fin (sz 1) → Bool, P0 x * headMarg (condP x) y *
            Real.log (layerZ r l h θ hrl k sz' hsz' π' y)) -
          P0 x * ((sz 1 : ℝ) * Real.log 2 - shannonEntropy (headMarg (condP x))) ≤
        P0 x * Real.log (layerZ r l h θ hrl (k + 1) sz hsz π x) := by
      intro x
      rcases eq_or_lt_of_le (hP0_nn x) with hxz | hxp
      · have hQz : ∀ Y, Q (x, Y) = 0 := fun Y =>
          (Finset.sum_eq_zero_iff_of_nonneg fun Y' _ => hQ.1 (x, Y')).mp hxz.symm Y (Finset.mem_univ _)
        simp [← hxz, hQz]
      · have hm_prob : IsProbDist (headMarg (condP x)) := by
          refine ⟨fun y => Finset.sum_nonneg fun Y _ => (hcond_prob x hxp).1 Y, ?_⟩
          dsimp [headMarg]
          rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := fun Y : LayerSigns k sz' => Y 0) (fun _ _ => Finset.mem_univ _)]
          exact (hcond_prob x hxp).2
        let W : (Fin (sz' 0) → Bool) → ℝ := fun y =>
          layerEnergy r l h (sz 0) (sz 1) (hsz 0) hrl (π 0) x y +
            θ * Real.log (layerZ r l h θ hrl k sz' hsz' π' y)
        have hg := gibbs_kl_le hm_prob W
        have hcard : (Fintype.card (Fin (sz' 0) → Bool) : ℝ) = (2 : ℝ) ^ sz 1 := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
        rw [hcard, Real.log_pow, ← inv_pow] at hg
        have hZ_eq : (2 : ℝ)⁻¹ ^ sz 1 * ∑ y : Fin (sz' 0) → Bool, Real.exp (W y) =
            layerZ r l h θ hrl (k + 1) sz hsz π x := by
          dsimp [layerZ, W, sz', π']; congr 1
          apply Finset.sum_congr rfl; intro y _
          rw [Real.exp_add, Real.rpow_def_of_pos (layerZ_pos r l h θ hrl k sz' hsz' π' y), mul_comm θ]
        rw [hZ_eq] at hg
        have hmul := mul_le_mul_of_nonneg_left hg hxp.le
        have hE_eq : P0 x * ∑ y : Fin (sz' 0) → Bool, headMarg (condP x) y *
              layerEnergy r l h (sz 0) (sz 1) (hsz 0) hrl (π 0) x y =
            ∑ Y : LayerSigns k sz', Q (x, Y) *
              layerEnergy r l h (sz 0) (sz 1) (hsz 0) hrl (π 0) x (Y 0) := by
          simp_rw [headMarg, Finset.sum_mul, Finset.mul_sum]
          rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
            (t := (Finset.univ : Finset (Fin (sz' 0) → Bool)))
            (g := fun Y : LayerSigns k sz' => Y 0) (fun _ _ => Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro y _
          apply Finset.sum_congr rfl; intro Y hY
          rw [(Finset.mem_filter.mp hY).2]
          dsimp [condP]; field_simp [hxp.ne']
        have hW_split : P0 x * ∑ y : Fin (sz' 0) → Bool, headMarg (condP x) y * W y =
            (∑ Y : LayerSigns k sz', Q (x, Y) *
              layerEnergy r l h (sz 0) (sz 1) (hsz 0) hrl (π 0) x (Y 0)) +
            θ * ∑ y : Fin (sz 1) → Bool, P0 x * headMarg (condP x) y *
              Real.log (layerZ r l h θ hrl k sz' hsz' π' y) := by
          rw [← hE_eq]
          dsimp only [W]; simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro y _; ring
        linarith only [hmul, hW_split]
    -- Apply IH to `condP x` and sum over `x`.
    have hIH_sum : ∀ x : Fin (sz 0) → Bool,
        P0 x * ((∑ i : Fin k, θ ^ i.val * ∑ Y : LayerSigns k sz',
            condP x Y * layerEnergy r l h (sz' i.castSucc) (sz' i.succ) (hsz' i) hrl
              (π' i) (Y i.castSucc) (Y i.succ)) -
          (∑ i : Fin k, θ ^ i.val * ((sz' i.succ : ℝ) * Real.log 2 -
            (prefEntropy (condP x) i.succ - prefEntropy (condP x) i.castSucc)))) ≤
        ∑ y : Fin (sz 1) → Bool, P0 x * headMarg (condP x) y *
          Real.log (layerZ r l h θ hrl k sz' hsz' π' y) := by
      intro x
      rcases eq_or_lt_of_le (hP0_nn x) with hxz | hxp
      · simp [← hxz]
      · have := sum_headMarg_log_layerZ_ge r l h θ hθ0 hrl k sz' hsz' π' (condP x) (hcond_prob x hxp)
        have hmul := mul_le_mul_of_nonneg_left this hxp.le
        refine hmul.trans_eq ?_
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    -- Relate conditional prefix entropy to unconditional prefix entropy via `shannonEntropy_chain`.
    have hP0_sum : ∑ x : Fin (sz 0) → Bool, P0 x = 1 := by
      simpa [P0, Fintype.sum_prod_type] using hQ.2
    have hpref0 : shannonEntropy P0 = prefEntropy P 0 := by
      rw [show P0 = headMarg P from funext fun x => (hP0_eq x).symm, shannonEntropy_headMarg_eq_pref0]
    have hpref_succ : ∀ t : Fin (k + 1),
        ∑ x : Fin (sz 0) → Bool, P0 x * prefEntropy (condP x) t =
          prefEntropy P t.succ - prefEntropy P 0 := by
      intro t
      let Pref := (j : Fin (t.val + 1)) → Fin (sz' ⟨j.val, by omega⟩) → Bool
      let proj : LayerSigns k sz' → Pref := fun Y j => Y ⟨j.val, by omega⟩
      let R : (Fin (sz 0) → Bool) × Pref → ℝ := fun ⟨x, pr⟩ =>
        ∑ Y ∈ Finset.univ.filter (fun Y => proj Y = pr), Q (x, Y)
      have hR : IsProbDist R := ⟨fun ⟨x, pr⟩ => Finset.sum_nonneg fun Y _ => hQ.1 _, by
        rw [Fintype.sum_prod_type]
        have : ∀ x, ∑ pr : Pref, R (x, pr) = P0 x := fun x => by
          dsimp [R, P0]
          exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        simp_rw [this]; exact hP0_sum⟩
      have hch := shannonEntropy_chain hR
      have hRA : (fun x => ∑ pr : Pref, R (x, pr)) = P0 := funext fun x => by
        dsimp [R, P0]; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      have hRA_pt : ∀ x, ∑ pr : Pref, R (x, pr) = P0 x := congrFun hRA
      dsimp only at hch; simp_rw [hRA_pt] at hch; rw [hpref0] at hch
      have hlhs : ∀ x, prefEntropy (condP x) t = shannonEntropy (fun pr => R (x, pr) / P0 x) :=
        fun x => by
          dsimp [prefEntropy, R, condP, proj]
          congr 1; ext pr; rw [Finset.sum_div]
      have hrhs : shannonEntropy R = prefEntropy P t.succ := by
        let Pref1 := (j : Fin (t.val + 2)) → Fin (sz ⟨j.val, by omega⟩) → Bool
        let e : ((Fin (sz 0) → Bool) × Pref) ≃ Pref1 :=
          Fin.consEquiv (fun j : Fin (t.val + 2) => Fin (sz ⟨j.val, by omega⟩) → Bool)
        rw [← shannonEntropy_congr e R]; dsimp [prefEntropy]; congr 1; ext pr1
        dsimp only [R]
        rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp splitSignsEquiv.symm,
          Fintype.sum_prod_type]
        calc
          ∑ Y : LayerSigns k sz', (if proj Y = (e.symm pr1).2 then Q ((e.symm pr1).1, Y) else 0) =
              ∑ x : Fin (sz 0) → Bool, if x = (e.symm pr1).1 then
                ∑ Y : LayerSigns k sz', (if proj Y = (e.symm pr1).2 then Q (x, Y) else 0) else 0 := by
            rw [Finset.sum_ite_eq']; simp
          _ = _ := by
            apply Finset.sum_congr rfl; intro x _
            by_cases hx : x = (e.symm pr1).1
            · subst hx; simp only [ite_true]
              apply Finset.sum_congr rfl; intro Y _
              have hiff : proj Y = (e.symm pr1).2 ↔
                  (fun j : Fin (t.val + 2) => splitSignsEquiv.symm ((e.symm pr1).1, Y) ⟨j.val, by omega⟩) =
                    pr1 := by
                constructor
                · intro h; funext j; refine Fin.cases ?_ (fun j' => ?_) j
                  · exact (congrFun (e.apply_symm_apply pr1) 0).symm
                  · exact (congrFun h j').trans (congrFun (e.apply_symm_apply pr1) j'.succ).symm
                · intro h; ext j' u
                  have hj := congrFun (congrFun h j'.succ) u
                  have he := congrFun (congrFun (e.apply_symm_apply pr1) j'.succ) u
                  exact hj.trans he.symm
              simp [hiff, Q]
            · simp only [hx, ite_false]; symm; apply Finset.sum_eq_zero; intro Y _
              split_ifs with h
              · exfalso; apply hx
                have h0 : x = pr1 0 := congrFun h 0
                have he : (e.symm pr1).1 = pr1 0 := congrFun (e.apply_symm_apply pr1) 0
                exact h0.trans he.symm
              · rfl
      simp_rw [hlhs]; rw [hch, hrhs]
    have hhead_ent : ∀ x, shannonEntropy (headMarg (condP x)) = prefEntropy (condP x) 0 := fun x =>
      shannonEntropy_headMarg_eq_pref0 (condP x)
    -- Combine across `x`.
    have hsum_all : ∑ x : Fin (sz 0) → Bool,
        ((∑ Y : LayerSigns k sz', Q (x, Y) * layerEnergy r l h (sz 0) (sz 1) (hsz 0) hrl (π 0) x (Y 0)) +
          θ * (P0 x * ((∑ i : Fin k, θ ^ i.val * ∑ Y : LayerSigns k sz',
              condP x Y * layerEnergy r l h (sz' i.castSucc) (sz' i.succ) (hsz' i) hrl
                (π' i) (Y i.castSucc) (Y i.succ)) -
            (∑ i : Fin k, θ ^ i.val * ((sz' i.succ : ℝ) * Real.log 2 -
              (prefEntropy (condP x) i.succ - prefEntropy (condP x) i.castSucc))))) -
          P0 x * ((sz 1 : ℝ) * Real.log 2 - prefEntropy (condP x) 0)) ≤
        ∑ x : Fin (sz 0) → Bool, headMarg P x * Real.log (layerZ r l h θ hrl (k + 1) sz hsz π x) := by
      apply Finset.sum_le_sum; intro x _
      rw [hP0_eq]
      have h1 := hgibbs x; rw [hhead_ent] at h1
      have h2 := mul_le_mul_of_nonneg_left (hIH_sum x) hθ0
      linarith
    refine le_trans ?_ hsum_all
    -- Simplify the sum over `x` on the RHS to match `Fin.sum_univ_succ` on `Fin (k + 1)`.
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hE0 : ∑ x, ∑ Y : LayerSigns k sz', Q (x, Y) *
          layerEnergy r l h (sz 0) (sz 1) (hsz 0) hrl (π 0) x (Y 0) =
        ∑ X : LayerSigns (k + 1) sz, P X *
          layerEnergy r l h (sz 0) (sz 1) (hsz 0) hrl (π 0) (X 0) (X 1) := by
      rw [← Equiv.sum_comp splitSignsEquiv.symm, Fintype.sum_prod_type]; rfl
    have hEtail : ∀ i : Fin k, ∑ x : Fin (sz 0) → Bool, P0 x * ∑ Y : LayerSigns k sz',
          condP x Y * layerEnergy r l h (sz' i.castSucc) (sz' i.succ) (hsz' i) hrl
            (π' i) (Y i.castSucc) (Y i.succ) =
        ∑ X : LayerSigns (k + 1) sz, P X *
          layerEnergy r l h (sz i.succ.castSucc) (sz i.succ.succ) (hsz i.succ) hrl
            (π i.succ) (X i.succ.castSucc) (X i.succ.succ) := fun i => by
      have hx : ∀ x, P0 x * ∑ Y : LayerSigns k sz', condP x Y *
            layerEnergy r l h (sz' i.castSucc) (sz' i.succ) (hsz' i) hrl
              (π' i) (Y i.castSucc) (Y i.succ) =
          ∑ Y : LayerSigns k sz', Q (x, Y) *
            layerEnergy r l h (sz' i.castSucc) (sz' i.succ) (hsz' i) hrl
              (π' i) (Y i.castSucc) (Y i.succ) := fun x => by
        rcases eq_or_lt_of_le (hP0_nn x) with hxz | hxp
        · have hQz : ∀ Y, Q (x, Y) = 0 := fun Y =>
            (Finset.sum_eq_zero_iff_of_nonneg fun Y' _ => hQ.1 (x, Y')).mp hxz.symm Y (Finset.mem_univ _)
          simp [← hxz, hQz]
        · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro Y _
          dsimp [condP]; field_simp [hxp.ne']
      simp_rw [hx]
      rw [← Equiv.sum_comp splitSignsEquiv.symm, Fintype.sum_prod_type]; rfl
    have hT1 : ∑ x, P0 x * ∑ i : Fin k, θ ^ i.val * ∑ Y : LayerSigns k sz',
          condP x Y * layerEnergy r l h (sz' i.castSucc) (sz' i.succ) (hsz' i) hrl
            (π' i) (Y i.castSucc) (Y i.succ) =
        ∑ i : Fin k, θ ^ i.val * ∑ X : LayerSigns (k + 1) sz, P X *
          layerEnergy r l h (sz i.succ.castSucc) (sz i.succ.succ) (hsz i.succ) hrl
            (π i.succ) (X i.succ.castSucc) (X i.succ.succ) := by
      rw [Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [← hEtail i, Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    have hT2 : ∑ x, P0 x * ∑ i : Fin k, θ ^ i.val * ((sz' i.succ : ℝ) * Real.log 2 -
          (prefEntropy (condP x) i.succ - prefEntropy (condP x) i.castSucc)) =
        ∑ i : Fin k, θ ^ i.val * ((sz i.succ.succ : ℝ) * Real.log 2 -
          (prefEntropy P i.succ.succ - prefEntropy P i.succ.castSucc)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      have : ∑ x, P0 x * (θ ^ i.val * ((sz' i.succ : ℝ) * Real.log 2 -
            (prefEntropy (condP x) i.succ - prefEntropy (condP x) i.castSucc))) =
          θ ^ i.val * ((∑ x, P0 x) * ((sz' i.succ : ℝ) * Real.log 2) -
            ((∑ x, P0 x * prefEntropy (condP x) i.succ) -
              (∑ x, P0 x * prefEntropy (condP x) i.castSucc))) := by
        simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [this, hP0_sum, one_mul, hpref_succ, hpref_succ, Fin.succ_castSucc]
      dsimp only [sz']; ring
    have hT0 : ∑ x, P0 x * ((sz 1 : ℝ) * Real.log 2 - prefEntropy (condP x) 0) =
        (sz 1 : ℝ) * Real.log 2 - (prefEntropy P 1 - prefEntropy P 0) := by
      have : ∑ x, P0 x * ((sz 1 : ℝ) * Real.log 2 - prefEntropy (condP x) 0) =
          (∑ x, P0 x) * ((sz 1 : ℝ) * Real.log 2) - ∑ x, P0 x * prefEntropy (condP x) 0 := by
        simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [this, hP0_sum, one_mul, hpref_succ 0]; rfl
    rw [Fin.sum_univ_succ (n := k), Fin.sum_univ_succ (n := k)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.val_succ, pow_succ']
    have hP0_sub : ∑ x : Fin (sz 0) → Bool, P0 x *
        ((∑ i : Fin k, θ ^ i.val * ∑ Y : LayerSigns k sz',
            condP x Y * layerEnergy r l h (sz' i.castSucc) (sz' i.succ) (hsz' i) hrl
              (π' i) (Y i.castSucc) (Y i.succ)) -
          ∑ i : Fin k, θ ^ i.val * ((sz' i.succ : ℝ) * Real.log 2 -
            (prefEntropy (condP x) i.succ - prefEntropy (condP x) i.castSucc))) =
        (∑ i : Fin k, θ ^ i.val * ∑ X : LayerSigns (k + 1) sz, P X *
            layerEnergy r l h (sz i.succ.castSucc) (sz i.succ.succ) (hsz i.succ) hrl
              (π i.succ) (X i.succ.castSucc) (X i.succ.succ)) -
          ∑ i : Fin k, θ ^ i.val * ((sz i.succ.succ : ℝ) * Real.log 2 -
            (prefEntropy P i.succ.succ - prefEntropy P i.succ.castSucc)) := by
      rw [Finset.sum_congr rfl fun x _ => mul_sub _ _ _, Finset.sum_sub_distrib, hT1, hT2]
    rw [hE0, hP0_sub, hT0, mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp_rw [mul_assoc]
    linarith

/-- `(G5)`: A copy of a layered graph `H` (missing `m_i` original slot occurrences in pair `i`)
    in a Hamming host satisfying `(G4)` forces a large `log rootZ`. -/
private lemma log_rootZ_ge_of_copy {r l d m : ℕ} (hr : 1 ≤ r) (hrl : 1 ≤ r + l) (hm : 1 ≤ m)
    {h θ z a η : ℝ} (hh0 : 0 ≤ h) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hz1 : z ≤ 1)
    (sz : Fin (d + 1) → ℕ) (hsz : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc)
    (π : SlotCfg r l d sz)
    (H : SimpleGraph (Σ i : Fin (d + 1), Fin (sz i)))
    (SX SY : (Fin m → Bool) → Bool)
    (hg4 : ∀ (ℓ : ℕ), ℓ ≤ ∑ i : Fin (d + 1), sz i →
      ∀ v : Fin ℓ → ({ x : Fin m → Bool // SX x = true } ⊕ { y : Fin m → Bool // SY y = true }),
        Function.Injective v →
        (Real.log 2 - a - η) * (ℓ : ℝ) ≤
          shannonEntropy (empLaw (fun c (j : Fin ℓ) =>
            Sum.elim Subtype.val Subtype.val (v j) c)))
    (φ : H.Copy (hammingGraph z SX SY).toSimpleGraph) :
    let Vwt : ℝ := ∑ i : Fin (d + 1), θ ^ i.val * (sz i : ℝ)
    let missed : Fin d → ℕ := fun i =>
      (open Classical in (Finset.univ.filter fun p : Fin (sz i.succ) × Fin r =>
        ¬ H.Adj ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩
          ⟨i.succ, p.1⟩).card)
    h * z * (Vwt - (sz 0 : ℝ)) - (a + η) * Vwt -
        (2 * h / (r : ℝ)) * ∑ i : Fin d, θ ^ (i.val + 1) * (missed i : ℝ) ≤
      Real.log (rootZ r l h θ hrl d sz hsz π) := by
  classical
  intro Vwt missed
  let word : ({ x : Fin m → Bool // SX x = true } ⊕ { y : Fin m → Bool // SY y = true }) →
      Fin m → Bool := Sum.elim Subtype.val Subtype.val
  let col : Fin m → LayerSigns d sz := fun c i u => word (φ ⟨i, u⟩) c
  let P : LayerSigns d sz → ℝ := empLaw col
  have hP : IsProbDist P := empLaw_isProbDist hm col
  have hm0 : IsProbDist (headMarg P) :=
    ⟨fun x => Finset.sum_nonneg fun X _ => hP.1 X, by
      dsimp [headMarg]
      rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun X : LayerSigns d sz => X 0) (fun _ _ => Finset.mem_univ _)]
      exact hP.2⟩
  have hroot_g := gibbs_kl_le hm0 (fun x => θ * Real.log (layerZ r l h θ hrl d sz hsz π x))
  have hcard0 : (Fintype.card (Fin (sz 0) → Bool) : ℝ) = (2 : ℝ) ^ sz 0 := by simp
  rw [hcard0, Real.log_pow, ← inv_pow] at hroot_g
  have hreq : (2 : ℝ)⁻¹ ^ sz 0 * ∑ x : Fin (sz 0) → Bool,
      Real.exp (θ * Real.log (layerZ r l h θ hrl d sz hsz π x)) = rootZ r l h θ hrl d sz hsz π := by
    dsimp [rootZ]; congr 1; apply Finset.sum_congr rfl; intro x _
    rw [Real.rpow_def_of_pos (layerZ_pos _ _ _ _ _ _ _ _ _ x), mul_comm]
  rw [hreq] at hroot_g
  have hpref0 : shannonEntropy (headMarg P) = prefEntropy P 0 :=
    shannonEntropy_headMarg_eq_pref0 P
  have hind := mul_le_mul_of_nonneg_left
    (sum_headMarg_log_layerZ_ge r l h θ hθ0 hrl d sz hsz π P hP) hθ0
  -- Entropy deficit bound via `(G4)` and summation by parts.
  have hpref_lb : ∀ t : Fin (d + 1),
      (Real.log 2 - a - η) * (∑ j : Fin (t.val + 1), (sz ⟨j.val, by omega⟩ : ℝ)) ≤
        prefEntropy P t := by
    intro t
    let T := Σ j : Fin (t.val + 1), Fin (sz ⟨j.val, by omega⟩)
    set ℓ := Fintype.card T
    have hℓ_eq : ℓ = ∑ j : Fin (t.val + 1), sz ⟨j.val, by omega⟩ := by
      simp [ℓ, T, Fintype.card_sigma]
    have hℓ_le : ℓ ≤ ∑ i : Fin (d + 1), sz i := by
      rw [hℓ_eq]
      let ι : Fin (t.val + 1) → Fin (d + 1) := fun j => ⟨j.val, by omega⟩
      have hι : Function.Injective ι := fun _ _ heq => Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) heq)
      rw [show ∑ j : Fin (t.val + 1), sz ⟨j.val, by omega⟩ = ∑ i ∈ Finset.univ.image ι, sz i from
        (Finset.sum_image fun _ _ _ _ h => hι h).symm]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    let eT : Fin ℓ ≃ T := (Fintype.equivFin T).symm
    let v : Fin ℓ → _ := fun idx => φ ⟨⟨(eT idx).1.val, by omega⟩, (eT idx).2⟩
    let fT : T → Σ i : Fin (d + 1), Fin (sz i) := fun p => ⟨⟨p.1.val, by omega⟩, p.2⟩
    have hfT : Function.Injective fT := by
      rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩ h
      simp only [fT, Sigma.mk.inj_iff] at h
      obtain rfl : j₁ = j₂ := Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) h.1)
      exact Sigma.ext rfl h.2
    have hv_inj : Function.Injective v := fun i₁ i₂ heq =>
      eT.injective (hfT (φ.injective heq))
    have hbound := hg4 ℓ hℓ_le v hv_inj
    have hℓ_r : (ℓ : ℝ) = ∑ j : Fin (t.val + 1), (sz ⟨j.val, by omega⟩ : ℝ) := by rw [hℓ_eq, Nat.cast_sum]
    rw [hℓ_r] at hbound
    refine hbound.trans_eq ?_
    let eArr : (Fin ℓ → Bool) ≃ ((j : Fin (t.val + 1)) → Fin (sz ⟨j.val, by omega⟩) → Bool) :=
      { toFun := fun f j u => f (eT.symm ⟨j, u⟩)
        invFun := fun g idx => g (eT idx).1 (eT idx).2
        left_inv := fun f => funext fun idx => by simp
        right_inv := fun g => funext fun j => funext fun u => by
          have he := eT.apply_symm_apply (⟨j, u⟩ : T)
          exact congrArg (fun p : T => g p.1 p.2) he }
    rw [← shannonEntropy_congr eArr]
    dsimp [prefEntropy]; congr 1; ext pr
    rw [show empLaw (fun c (idx : Fin ℓ) => word (v idx) c) (eArr.symm pr) =
        empLaw ((fun X : LayerSigns d sz => fun j : Fin (t.val + 1) => X ⟨j.val, by omega⟩) ∘ col) pr by
      dsimp [empLaw]; congr 3; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; ext j u
        have hc := congrFun h (eT.symm ⟨j, u⟩)
        dsimp only [eArr, Equiv.coe_fn_symm_mk] at hc
        rw [show word (v (eT.symm ⟨j, u⟩)) c = word (φ ⟨⟨j.val, by omega⟩, u⟩) c from
          congrArg (fun p : T => word (φ ⟨⟨p.1.val, by omega⟩, p.2⟩) c) (eT.apply_symm_apply ⟨j, u⟩),
          show pr (eT (eT.symm ⟨j, u⟩)).1 (eT (eT.symm ⟨j, u⟩)).2 = pr j u from
          congrArg (fun p : T => pr p.1 p.2) (eT.apply_symm_apply ⟨j, u⟩)] at hc
        exact hc
      · intro h; ext idx
        have := congrFun (congrFun h (eT idx).1) (eT idx).2
        simpa [eArr, v, col] using this]
    exact empLaw_comp col _ pr
  let b : Fin (d + 1) → ℝ := Fin.cases ((sz 0 : ℝ) * Real.log 2 - prefEntropy P 0)
    (fun i => (sz i.succ : ℝ) * Real.log 2 - (prefEntropy P i.succ - prefEntropy P i.castSucc))
  have hb_pref : ∀ t : Fin (d + 1),
      ∑ j : Fin (t.val + 1), b ⟨j.val, by omega⟩ ≤
        ∑ j : Fin (t.val + 1), (a + η) * (sz ⟨j.val, by omega⟩ : ℝ) := by
    intro ⟨tv, htv⟩
    have htele : ∀ n (hn : n < d + 1),
        ∑ j : Fin (n + 1), b ⟨j.val, by omega⟩ =
          (∑ j : Fin (n + 1), (sz ⟨j.val, by omega⟩ : ℝ)) * Real.log 2 -
            prefEntropy P ⟨n, hn⟩ := by
      intro n; induction n with
      | zero => intro hn; simp [b]
      | succ k ih =>
        intro hn
        rw [Fin.sum_univ_castSucc (n := k + 1), Fin.sum_univ_castSucc (n := k + 1)]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have hbl : b ⟨k + 1, hn⟩ = (sz ⟨k + 1, hn⟩ : ℝ) * Real.log 2 -
            (prefEntropy P ⟨k + 1, hn⟩ - prefEntropy P ⟨k, by omega⟩) := by
          have : (⟨k + 1, hn⟩ : Fin (d + 1)) = Fin.succ ⟨k, by omega⟩ := rfl
          rw [this]; simp [b]
        rw [hbl]; ring
    rw [htele tv htv, ← Finset.mul_sum]
    linarith [hpref_lb ⟨tv, htv⟩]
  have hdef_le : ∑ i : Fin (d + 1), θ ^ i.val * b i ≤ (a + η) * Vwt := by
    calc
      ∑ i : Fin (d + 1), θ ^ i.val * b i ≤
          ∑ i : Fin (d + 1), θ ^ i.val * ((a + η) * (sz i : ℝ)) :=
        sum_by_parts_geom_le hθ0 hθ1 b _ hb_pref
      _ = (a + η) * Vwt := by
        dsimp [Vwt]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  -- Energy lower bound via Hamming adjacency.
  have hmr : (0 : ℝ) < (m : ℝ) := by positivity
  have hrr : (0 : ℝ) < (r : ℝ) := by positivity
  have hE_ge : ∀ i : Fin d,
      h * z * (sz i.succ : ℝ) - (2 * h / (r : ℝ)) * (missed i : ℝ) ≤
        ∑ X : LayerSigns d sz, P X * layerEnergy r l h (sz i.castSucc) (sz i.succ) (hsz i) hrl
          (π i) (X i.castSucc) (X i.succ) := by
    intro i
    rw [sum_empLaw_mul]
    simp_rw [layerEnergy, Finset.mul_sum]
    rw [Finset.sum_comm]

    have hswap : ∑ c : Fin m, ∑ j : Fin (sz i.succ), ∑ t : Fin r,
          (m : ℝ)⁻¹ * (h / (r : ℝ) * (degSign (col c i.succ j) *
            degSign (col c i.castSucc (slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) j t)))) =
        h / (r : ℝ) * ∑ p : Fin (sz i.succ) × Fin r,
          (m : ℝ)⁻¹ * ∑ c : Fin m,
            degSign (word (φ ⟨i.succ, p.1⟩) c) *
              degSign (word (φ ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩) c) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro t _
      apply Finset.sum_congr rfl; intro c _; dsimp [col]; ring
    have hrew : ∑ c : Fin m, (m : ℝ)⁻¹ * (h / (r : ℝ) * ∑ j : Fin (sz i.succ),
          degSign (col c i.succ j) * ∑ t : Fin r,
            degSign (col c i.castSucc (slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) j t))) =
        h / (r : ℝ) * ∑ p : Fin (sz i.succ) × Fin r,
          (m : ℝ)⁻¹ * ∑ c : Fin m,
            degSign (word (φ ⟨i.succ, p.1⟩) c) *
              degSign (word (φ ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩) c) := by
      rw [← hswap]
      apply Finset.sum_congr rfl; intro c _
      simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    -- Apply pointwise bound per slot `p = (j, t)`.
    have hslot : ∀ p : Fin (sz i.succ) × Fin r,
        (if H.Adj ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩
            ⟨i.succ, p.1⟩ then z else z - 2) ≤
        (m : ℝ)⁻¹ * ∑ c : Fin m,
          degSign (word (φ ⟨i.succ, p.1⟩) c) *
            degSign (word (φ ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩) c) := by
      intro p
      split_ifs with hadj
      · have hg := φ.toHom.map_rel hadj
        dsimp [BipGraph.toSimpleGraph, hammingGraph] at hg
        have hin : z * (m : ℝ) ≤ ∑ c : Fin m,
            degSign (word (φ ⟨i.succ, p.1⟩) c) *
              degSign (word (φ ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩) c) := by
          generalize φ.toHom ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩ = xu at hg ⊢
          generalize φ.toHom ⟨i.succ, p.1⟩ = xv at hg ⊢
          rcases xu with a | a <;> rcases xv with b | b
          · exact False.elim hg
          · dsimp only [hammingAdj, word, Sum.elim] at hg ⊢
            rwa [Finset.sum_congr rfl fun c _ => mul_comm _ _]
          · dsimp only [hammingAdj, word, Sum.elim] at hg ⊢; exact hg
          · exact False.elim hg
        rw [← div_eq_inv_mul, le_div_iff₀ hmr]; exact hin
      · have hneg : -(m : ℝ) ≤ ∑ c : Fin m,
            degSign (word (φ ⟨i.succ, p.1⟩) c) *
              degSign (word (φ ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩) c) := by
          calc -(m : ℝ) = ∑ _c : Fin m, (-1 : ℝ) := by simp
            _ ≤ _ := Finset.sum_le_sum fun c _ => degSign_mul_ge_neg_one _ _
        rw [← div_eq_inv_mul, le_div_iff₀ hmr]; nlinarith
    have hsum_p : (r : ℝ) * (sz i.succ : ℝ) * z - 2 * (missed i : ℝ) ≤
        ∑ p : Fin (sz i.succ) × Fin r,
          (m : ℝ)⁻¹ * ∑ c : Fin m,
            degSign (word (φ ⟨i.succ, p.1⟩) c) *
              degSign (word (φ ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩) c) := by
      calc
        (r : ℝ) * (sz i.succ : ℝ) * z - 2 * (missed i : ℝ) =
            ∑ p : Fin (sz i.succ) × Fin r,
              (if H.Adj ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩
                ⟨i.succ, p.1⟩ then z else z - 2) := by
          have : ∑ p : Fin (sz i.succ) × Fin r,
              (if H.Adj ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩
                ⟨i.succ, p.1⟩ then z else z - 2) =
              ∑ p : Fin (sz i.succ) × Fin r, (z -
                if ¬ H.Adj ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) p.1 p.2⟩
                  ⟨i.succ, p.1⟩ then (2 : ℝ) else 0) := by
            apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
          rw [this, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
            Finset.sum_const_zero, add_zero, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
          dsimp [missed]; push_cast; ring
        _ ≤ _ := Finset.sum_le_sum fun p _ => hslot p
    have hmul := mul_le_mul_of_nonneg_left hsum_p (div_nonneg hh0 hrr.le)
    have hlhs : h / (r : ℝ) * ((r : ℝ) * (sz i.succ : ℝ) * z - 2 * (missed i : ℝ)) =
        h * z * (sz i.succ : ℝ) - 2 * h / (r : ℝ) * (missed i : ℝ) := by
      field_simp [hrr.ne']
    rw [hlhs] at hmul
    exact hmul.trans_eq (by rw [← hrew]; simp_rw [Finset.mul_sum])
  have hEtot : h * z * (Vwt - (sz 0 : ℝ)) -
        (2 * h / (r : ℝ)) * ∑ i : Fin d, θ ^ (i.val + 1) * (missed i : ℝ) ≤
      θ * ∑ i : Fin d, θ ^ i.val * ∑ X : LayerSigns d sz,
        P X * layerEnergy r l h (sz i.castSucc) (sz i.succ) (hsz i) hrl
          (π i) (X i.castSucc) (X i.succ) := by
    have hVsub : Vwt - (sz 0 : ℝ) = ∑ i : Fin d, θ ^ (i.val + 1) * (sz i.succ : ℝ) := by
      dsimp [Vwt]; rw [Fin.sum_univ_succ]; simp
    rw [hVsub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum; intro i _
    have hm := mul_le_mul_of_nonneg_left (hE_ge i) (pow_nonneg hθ0 (i.val + 1))
    rw [pow_succ'] at hm
    linarith only [hm, show θ * θ ^ i.val * (h * z * (sz i.succ : ℝ) - 2 * h / (r : ℝ) * (missed i : ℝ)) =
      h * z * (θ ^ (i.val + 1) * (sz i.succ : ℝ)) - 2 * h / (r : ℝ) * (θ ^ (i.val + 1) * (missed i : ℝ)) by
      rw [pow_succ']; ring,
      show θ * θ ^ i.val * (∑ X : LayerSigns d sz, P X * layerEnergy r l h (sz i.castSucc) (sz i.succ) (hsz i) hrl
        (π i) (X i.castSucc) (X i.succ)) =
      θ * (θ ^ i.val * ∑ X : LayerSigns d sz, P X * layerEnergy r l h (sz i.castSucc) (sz i.succ) (hsz i) hrl
        (π i) (X i.castSucc) (X i.succ)) by ring]
  have hdef_split : ((sz 0 : ℝ) * Real.log 2 - prefEntropy P 0) +
      θ * ∑ i : Fin d, θ ^ i.val * ((sz i.succ : ℝ) * Real.log 2 -
        (prefEntropy P i.succ - prefEntropy P i.castSucc)) =
      ∑ i : Fin (d + 1), θ ^ i.val * b i := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', b, Fin.cases_zero,
      Fin.cases_succ, mul_assoc]
  have hroot_rw : ∑ x : Fin (sz 0) → Bool, headMarg P x * (θ * Real.log (layerZ r l h θ hrl d sz hsz π x)) =
      θ * ∑ x : Fin (sz 0) → Bool, headMarg P x * Real.log (layerZ r l h θ hrl d sz hsz π x) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
  rw [hroot_rw, hpref0] at hroot_g
  linarith

/-- Uniform-permutation transfer via the binomial mode bound. -/
private lemma perm_avg_le_iid {M k : ℕ} (hM : 1 ≤ M) (c : Fin M → Bool)
    (hc : (Finset.univ.filter fun p : Fin M => c p = true).card = k)
    {Φ : (Fin M → Bool) → ℝ} (hΦ : ∀ σ, 0 ≤ Φ σ) :
    let u : ℝ := (2 * (k : ℝ) - (M : ℝ)) / (M : ℝ)
    ((M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M), Φ (fun p => c (π p))) ≤
      ((M : ℝ) + 1) * ∑ σ : Fin M → Bool, (∏ p : Fin M, degSignProb u (σ p)) * Φ σ := by
  intro u
  have hk : k ≤ M := hc ▸ ((Finset.card_filter_le _ _).trans (by simp))
  have hMr : (0 : ℝ) < (M : ℝ) := by positivity
  let Slice : Finset (Fin M → Bool) := Finset.univ.filter fun σ =>
    (Finset.univ.filter fun p => σ p = true).card = k
  have hc_mem : c ∈ Slice := by simp [Slice, hc]
  have hmaps : ∀ π : Equiv.Perm (Fin M), (fun p => c (π p)) ∈ Slice := by
    intro π; simp only [Slice, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hc]
    apply Finset.card_bij (fun p _ => π p)
    · intro p hp; simpa using hp
    · intro _ _ _ _ h; exact π.injective h
    · intro p hp; exact ⟨π.symm p, by simpa using hp, π.apply_symm_apply p⟩
  let stab := Finset.univ.filter fun π : Equiv.Perm (Fin M) => (fun p => c (π p)) = c
  have hfiber_eq : ∀ σ ∈ Slice,
      (Finset.univ.filter fun π : Equiv.Perm (Fin M) => (fun p => c (π p)) = σ).card = stab.card := by
    intro σ hσ
    have hσc : (Finset.univ.filter fun p => σ p = true).card = k := (Finset.mem_filter.mp hσ).2
    have hcf : (Finset.univ.filter fun p => c p = false).card = M - k := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (p := fun p => c p = true)
      simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin, hc] at this; omega
    have hσf : (Finset.univ.filter fun p => σ p = false).card = M - k := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (p := fun p => σ p = true)
      simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin, hσc] at this; omega
    let et : { p : Fin M // σ p = true } ≃ { p : Fin M // c p = true } :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hc, hσc])
    let ef : { p : Fin M // σ p = false } ≃ { p : Fin M // c p = false } :=
      Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hcf, hσf])
    let τ : Equiv.Perm (Fin M) :=
      { toFun := fun p => if hp : σ p = true then (et ⟨p, hp⟩).1
          else (ef ⟨p, Bool.eq_false_iff.mpr hp⟩).1
        invFun := fun q => if hq : c q = true then (et.symm ⟨q, hq⟩).1
          else (ef.symm ⟨q, Bool.eq_false_iff.mpr hq⟩).1
        left_inv := fun p => by
          dsimp only
          by_cases hp : σ p = true
          · simp only [hp, ↓reduceDIte]
            have h1 := (et ⟨p, hp⟩).2
            simp only [h1, ↓reduceDIte]
            exact congrArg Subtype.val (et.symm_apply_apply _)
          · rw [dite_eq_right_of_eq_false (eq_false hp)]
            have h2 := (ef ⟨p, Bool.eq_false_iff.mpr hp⟩).2
            rw [dite_eq_right_of_eq_false (by rw [h2]; decide)]
            exact congrArg Subtype.val (ef.symm_apply_apply _)
        right_inv := fun q => by
          dsimp only
          by_cases hq : c q = true
          · simp only [hq, ↓reduceDIte]
            have h1 := (et.symm ⟨q, hq⟩).2
            simp only [h1, ↓reduceDIte]
            exact congrArg Subtype.val (et.apply_symm_apply _)
          · rw [dite_eq_right_of_eq_false (eq_false hq)]
            have h2 := (ef.symm ⟨q, Bool.eq_false_iff.mpr hq⟩).2
            rw [dite_eq_right_of_eq_false (by rw [h2]; decide)]
            exact congrArg Subtype.val (ef.apply_symm_apply _) }
    have hcτ : ∀ p, c (τ p) = σ p := fun p => by
      change c (if hp : σ p = true then (et ⟨p, hp⟩).1 else (ef ⟨p, Bool.eq_false_iff.mpr hp⟩).1) = σ p
      by_cases hp : σ p = true
      · simp only [hp, ↓reduceDIte]; exact (et ⟨p, hp⟩).2
      · rw [dite_eq_right_of_eq_false (eq_false hp)]
        exact (ef ⟨p, Bool.eq_false_iff.mpr hp⟩).2.trans (Bool.eq_false_iff.mpr hp).symm
    symm
    apply Finset.card_bij (fun π _ => τ.trans π)
    · intro π hπ
      have hπc := (Finset.mem_filter.mp hπ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      ext p; rw [congrFun hπc (τ p), hcτ p]
    · intro π₁ _ π₂ _ heq
      ext q; exact congrArg Fin.val (by simpa using Equiv.congr_fun heq (τ.symm q))
    · intro π hπ
      have hπσ := (Finset.mem_filter.mp hπ).2
      refine ⟨τ.symm.trans π, ?_, by ext p; simp⟩
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      ext q; rw [congrFun hπσ (τ.symm q), ← hcτ (τ.symm q), τ.apply_symm_apply]
  have hslice_card : Slice.card = M.choose k := by
    rw [show M.choose k = (Finset.powersetCard k (Finset.univ : Finset (Fin M))).card by simp]
    apply Finset.card_bij (fun σ _ => Finset.univ.filter fun p => σ p = true)
    · intro σ hσ; simp [(Finset.mem_filter.mp hσ).2]
    · intro σ₁ _ σ₂ _ h; ext p
      have := Finset.ext_iff.mp h p; simpa using this
    · intro A hA
      refine ⟨fun p => decide (p ∈ A), ?_, by ext p; simp⟩
      simp only [Slice, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      simpa using (Finset.mem_powersetCard.mp hA).2
  have hfac_eq : M.choose k * stab.card = M.factorial := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Equiv.Perm (Fin M))))
      (t := Slice) (f := fun π p => c (π p)) (fun π _ => hmaps π)
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [h1, Finset.sum_congr rfl hfiber_eq, Finset.sum_const, smul_eq_mul, hslice_card]
  have hch_pos : (0 : ℝ) < (M.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  have hperm_sum : ∑ π : Equiv.Perm (Fin M), Φ (fun p => c (π p)) =
      (stab.card : ℝ) * ∑ σ ∈ Slice, Φ σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Slice)
      (g := fun π p => c (π p)) (fun π _ => hmaps π), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro σ hσ
    rw [Finset.sum_congr rfl (fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]),
      Finset.sum_const, hfiber_eq σ hσ, nsmul_eq_mul]
  have havg_eq : (M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M), Φ (fun p => c (π p)) =
      (M.choose k : ℝ)⁻¹ * ∑ σ ∈ Slice, Φ σ := by
    rw [hperm_sum, ← hfac_eq, Nat.cast_mul]
    have hstab_ne : (stab.card : ℝ) ≠ 0 := by
      have hsn : stab.card ≠ 0 := fun hz => by
        rw [hz, mul_zero] at hfac_eq; exact (Nat.factorial_pos M).ne' hfac_eq.symm
      exact_mod_cast hsn
    field_simp [hch_pos.ne', hstab_ne]
  have hp_eq : (1 + u) / 2 = (k : ℝ) / (M : ℝ) := by dsimp [u]; field_simp [hMr.ne']; ring
  have hq_eq : (1 - u) / 2 = ((M - k : ℕ) : ℝ) / (M : ℝ) := by
    rw [Nat.cast_sub hk]; dsimp [u]; field_simp [hMr.ne']; ring
  have hu0 : -1 ≤ u := by
    have : (0 : ℝ) ≤ (k : ℝ) / (M : ℝ) := by positivity
    linarith
  have hu1 : u ≤ 1 := by
    have : (0 : ℝ) ≤ ((M - k : ℕ) : ℝ) / (M : ℝ) := by positivity
    linarith
  have hslice_wt : ∀ σ ∈ Slice, ∏ p : Fin M, degSignProb u (σ p) =
      ((k : ℝ) / (M : ℝ)) ^ k * (((M - k : ℕ) : ℝ) / (M : ℝ)) ^ (M - k) := fun σ hσ => by
    rw [prod_degSignProb_eq_pow, hp_eq, hq_eq]
    have ht : (Finset.univ.filter fun p => σ p = true).card = k := (Finset.mem_filter.mp hσ).2
    have hf : (Finset.univ.filter fun p => σ p = false).card = M - k := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
        (p := fun p => σ p = true)
      simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin, ht] at this; omega
    rw [ht, hf]
  have hbm := binom_mode_ge M k hk
  have hiid_ge : (((k : ℝ) / (M : ℝ)) ^ k * (((M - k : ℕ) : ℝ) / (M : ℝ)) ^ (M - k)) *
      ∑ σ ∈ Slice, Φ σ ≤ ∑ σ : Fin M → Bool, (∏ p : Fin M, degSignProb u (σ p)) * Φ σ := by
    calc
      _ = ∑ σ ∈ Slice, (∏ p : Fin M, degSignProb u (σ p)) * Φ σ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro σ hσ; rw [hslice_wt σ hσ]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun σ =>
        mul_nonneg (prod_degSignProb_nonneg hu0 hu1 σ) (hΦ σ)
  have hsum_nn : 0 ≤ ∑ σ ∈ Slice, Φ σ := Finset.sum_nonneg fun σ _ => hΦ σ
  rw [havg_eq]
  have hcoef : (M.choose k : ℝ)⁻¹ ≤ ((M : ℝ) + 1) *
      (((k : ℝ) / (M : ℝ)) ^ k * (((M - k : ℕ) : ℝ) / (M : ℝ)) ^ (M - k)) := by
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    rw [inv_le_iff_one_le_mul₀' hch_pos]
    have := (div_le_iff₀' hM1).mp hbm
    linarith
  calc
    (M.choose k : ℝ)⁻¹ * ∑ σ ∈ Slice, Φ σ ≤
        ((M : ℝ) + 1) * (((k : ℝ) / (M : ℝ)) ^ k * (((M - k : ℕ) : ℝ) / (M : ℝ)) ^ (M - k)) *
          ∑ σ ∈ Slice, Φ σ := mul_le_mul_of_nonneg_right hcoef hsum_nn
    _ ≤ ((M : ℝ) + 1) * ∑ σ : Fin M → Bool, (∏ p : Fin M, degSignProb u (σ p)) * Φ σ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hiid_ge (by positivity)

/-- Recursive upper-bound exponent `R_k` in `(G6)`/`(BB5)`. -/
private def layerR (r l : ℕ) (θ Fstar : ℝ) : (k : ℕ) → (Fin (k + 1) → ℕ) → ℝ
  | 0, _ => 0
  | k + 1, sz => θ * (sz 1 : ℝ) * Fstar + θ * layerR r l θ Fstar k (fun i => sz i.succ) +
      Real.log ((((r + l) * sz 0 : ℕ) : ℝ) + 1) + Real.log ((sz 1 : ℝ) + 1)

private def szNextR : (k : ℕ) → (Fin (k + 1) → ℕ) → ℝ
  | 0, _ => 0
  | _ + 1, sz => (sz 1 : ℝ)

/-- `(G6)` with balanced-layer permutation factor `(M_i + 1)`. -/
private lemma mean_layerZ_rpow_le {r l : ℕ} (hrl : 1 ≤ r + l) {h θ D w kc : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hD0 : 0 ≤ D) (hkc0 : 0 ≤ kc)
    (hbb2 : ∀ u v : ℝ, -1 ≤ u → u ≤ 1 →
      freeF r (h / (r : ℝ)) θ u (w * v) - w * v ^ 2 ≤
        freeF r (h / (r : ℝ)) θ 0 0 + kc * u ^ 2 - D * kc * v ^ 2) :
    ∀ (k : ℕ) (sz : Fin (k + 1) → ℕ)
      (_ : ∀ i : Fin (k + 1), 1 ≤ sz i)
      (hsz : ∀ i : Fin k, r * sz i.succ ≤ (r + l) * sz i.castSucc)
      (_ : ∀ i : Fin k, θ * (sz i.succ : ℝ) ≤ D * (sz i.castSucc : ℝ))
      (x : Fin (sz 0) → Bool),
      (Fintype.card (SlotCfg r l k sz) : ℝ)⁻¹ *
        ∑ π : SlotCfg r l k sz, (layerZ r l h θ hrl k sz hsz π x) ^ θ ≤
      Real.exp (layerR r l θ (freeF r (h / (r : ℝ)) θ 0 0) k sz +
        θ * szNextR k sz * kc * degMeanSign x ^ 2)
  | 0, sz, _, _, _, _ => by
    simp [layerZ, layerR, szNextR, Real.one_rpow]
  | k + 1, sz, hsz_pos, hsz, hsz_D, x => by
    let L₀ := sz 0
    let L₁ := sz 1
    let M := (r + l) * L₀
    let q := h / (r : ℝ)
    let u := degMeanSign x
    let Fstar := freeF r q θ 0 0
    have hL₀_pos : 1 ≤ L₀ := hsz_pos 0
    have hL₁_pos : 1 ≤ L₁ := hsz_pos 1
    have hM_pos : 1 ≤ M := Nat.mul_pos hrl hL₀_pos
    have hu_mem : -1 ≤ u ∧ u ≤ 1 := by
      have := degMeanSign_sq_le_one x; constructor <;> nlinarith
    let sz' : Fin (k + 1) → ℕ := fun i => sz i.succ
    let hsz' : ∀ i : Fin k, r * sz' i.succ ≤ (r + l) * sz' i.castSucc := fun i => hsz i.succ
    -- Split `y` by count `s : Fin (L₁ + 1)` of `true` entries.
    let Ys (s : Fin (L₁ + 1)) : Finset (Fin L₁ → Bool) :=
      Finset.univ.filter fun y => (Finset.univ.filter fun j => y j = true).card = s.val
    let vs (s : Fin (L₁ + 1)) : ℝ := (2 * (s.val : ℝ) - (L₁ : ℝ)) / (L₁ : ℝ)
    have hvs_eq : ∀ s (y : Fin L₁ → Bool), y ∈ Ys s → degMeanSign y = vs s := fun s y hy => by
      dsimp [degMeanSign, vs]; rw [degSignSum_eq_two_mul_card_sub, (Finset.mem_filter.mp hy).2]
    let term (s : Fin (L₁ + 1)) (π₀ : Equiv.Perm (Fin M)) (π' : SlotCfg r l k sz') : ℝ :=
      (2 : ℝ)⁻¹ ^ L₁ * ∑ y ∈ Ys s,
        Real.exp (layerEnergy r l h L₀ L₁ (hsz 0) hrl π₀ x y) *
          (layerZ r l h θ hrl k sz' hsz' π' y) ^ θ
    have hsplit_Z : ∀ π₀ π',
        layerZ r l h θ hrl (k + 1) sz hsz (splitCfgEquiv.symm (π₀, π')) x =
          ∑ s : Fin (L₁ + 1), term s π₀ π' := fun π₀ π' => by
      dsimp [layerZ, term]
      rw [← Finset.mul_sum]; congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin (L₁ + 1))))
        (g := fun y : Fin L₁ → Bool =>
          ⟨(Finset.univ.filter fun j => y j = true).card,
            Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr (by ext y; simp [Ys, Fin.ext_iff])
      intro y _; rfl
    have hterm_nn : ∀ s π₀ π', 0 ≤ term s π₀ π' := fun s π₀ π' =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ =>
        mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg (layerZ_pos r l h θ hrl k sz' hsz' π' y).le θ))
    -- Bound average of `(term s π₀ π')^θ` over `(π₀, π')`.
    have hterm_avg : ∀ s : Fin (L₁ + 1),
        (M.factorial : ℝ)⁻¹ * ∑ π₀ : Equiv.Perm (Fin M),
          (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ * ∑ π' : SlotCfg r l k sz',
            (term s π₀ π') ^ θ ≤
        ((M : ℝ) + 1) * Real.exp (θ * (L₁ : ℝ) * Fstar +
          θ * layerR r l θ Fstar k sz' + θ * (L₁ : ℝ) * kc * u ^ 2) := by
      intro s
      set v := vs s
      -- Rewrite `term s π₀ π'` using the tilted measure `μ_v`.
      have hfactor : ∀ π₀ π',
          let fld : Fin L₁ → ℝ := fun j =>
            q * (∑ t : Fin r, degSign (x (slotParent r l L₀ L₁ (hsz 0) hrl π₀ j t))) + w * v
          let μv : (Fin L₁ → Bool) → ℝ := fun y =>
            ∏ j : Fin L₁, Real.exp (fld j * degSign (y j)) / (2 * Real.cosh (fld j))
          term s π₀ π' = Real.exp (-(w * v ^ 2 * (L₁ : ℝ))) * (∏ j : Fin L₁, Real.cosh (fld j)) *
            ∑ y ∈ Ys s, μv y * (layerZ r l h θ hrl k sz' hsz' π' y) ^ θ := by
        intro π₀ π' fld μv
        dsimp [term]
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y hy
        have hsum_y : ∑ j : Fin L₁, degSign (y j) = v * (L₁ : ℝ) := by
          have := hvs_eq s y hy
          dsimp only [degMeanSign, degSignSum] at this
          change (∑ j : Fin L₁, degSign (y j)) / (L₁ : ℝ) = v at this
          rw [← this, div_mul_cancel₀ _ (by positivity : (L₁ : ℝ) ≠ 0)]
        have hexp_eq : (∏ j : Fin L₁, Real.cosh (fld j)) * μv y =
            (2 : ℝ)⁻¹ ^ L₁ * Real.exp (∑ j : Fin L₁, fld j * degSign (y j)) := by
          dsimp [μv]
          rw [← Finset.prod_mul_distrib, Real.exp_sum]
          calc
            ∏ j : Fin L₁, Real.cosh (fld j) *
                (Real.exp (fld j * degSign (y j)) / (2 * Real.cosh (fld j))) =
                ∏ j : Fin L₁, (2 : ℝ)⁻¹ * Real.exp (fld j * degSign (y j)) := by
              apply Finset.prod_congr rfl; intro j _
              have hc : Real.cosh (fld j) ≠ 0 := (Real.cosh_pos _).ne'
              field_simp [hc]
            _ = (2 : ℝ)⁻¹ ^ L₁ * ∏ j : Fin L₁, Real.exp (fld j * degSign (y j)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have he_eq : layerEnergy r l h L₀ L₁ (hsz 0) hrl π₀ x y =
            -(w * v ^ 2 * (L₁ : ℝ)) + ∑ j : Fin L₁, fld j * degSign (y j) := by
          have : ∑ j : Fin L₁, fld j * degSign (y j) =
              layerEnergy r l h L₀ L₁ (hsz 0) hrl π₀ x y + w * v * ∑ j : Fin L₁, degSign (y j) := by
            dsimp only [fld, layerEnergy, q, L₀, L₁]
            simp only [add_mul, Finset.sum_add_distrib]
            rw [Finset.mul_sum, Finset.mul_sum]
            congr 1; apply Finset.sum_congr rfl; intro j _; ring
          rw [this, hsum_y]; ring
        rw [he_eq, Real.exp_add]
        calc
          (2 : ℝ)⁻¹ ^ L₁ * (Real.exp (-(w * v ^ 2 * (L₁ : ℝ))) *
              Real.exp (∑ j : Fin L₁, fld j * degSign (y j)) *
              (layerZ r l h θ hrl k sz' hsz' π' y) ^ θ) =
              Real.exp (-(w * v ^ 2 * (L₁ : ℝ))) *
                ((2 : ℝ)⁻¹ ^ L₁ * Real.exp (∑ j : Fin L₁, fld j * degSign (y j))) *
                (layerZ r l h θ hrl k sz' hsz' π' y) ^ θ := by ring
          _ = Real.exp (-(w * v ^ 2 * (L₁ : ℝ))) * ((∏ j : Fin L₁, Real.cosh (fld j)) * μv y) *
                (layerZ r l h θ hrl k sz' hsz' π' y) ^ θ := by rw [← hexp_eq]
          _ = _ := by ring
      -- Inner average over `π'` using concavity of `rpow θ`.
      have hinner : ∀ π₀ : Equiv.Perm (Fin M),
          (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ * ∑ π' : SlotCfg r l k sz', (term s π₀ π') ^ θ ≤
          Real.exp (-(θ * w * v ^ 2 * (L₁ : ℝ))) *
            (∏ j : Fin L₁, coshPow θ (q * (∑ t : Fin r,
              degSign (x (slotParent r l L₀ L₁ (hsz 0) hrl π₀ j t))) + w * v)) *
            Real.exp (θ * (layerR r l θ Fstar k sz' + θ * szNextR k sz' * kc * v ^ 2)) := by
        intro π₀
        let fld : Fin L₁ → ℝ := fun j =>
          q * (∑ t : Fin r, degSign (x (slotParent r l L₀ L₁ (hsz 0) hrl π₀ j t))) + w * v
        let μv : (Fin L₁ → Bool) → ℝ := fun y =>
          ∏ j : Fin L₁, Real.exp (fld j * degSign (y j)) / (2 * Real.cosh (fld j))
        have hμv_nn : ∀ y, 0 ≤ μv y := fun y =>
          Finset.prod_nonneg fun j _ => div_nonneg (Real.exp_pos _).le (by positivity)
        have hμv_sum : ∑ y : Fin L₁ → Bool, μv y = 1 := by
          dsimp [μv]
          rw [← Fintype.prod_sum (fun j b => Real.exp (fld j * degSign b) / (2 * Real.cosh (fld j)))]
          apply Finset.prod_eq_one; intro j _
          rw [Fintype.sum_bool]
          simp only [degSign, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg]
          rw [← add_div, Real.cosh_eq]
          have : Real.exp (fld j) + Real.exp (-fld j) ≠ 0 := by positivity
          field_simp [this]
        let A : SlotCfg r l k sz' → ℝ := fun π' =>
          ∑ y ∈ Ys s, μv y * (layerZ r l h θ hrl k sz' hsz' π' y) ^ θ
        have hA_nn : ∀ π', 0 ≤ A π' := fun π' => Finset.sum_nonneg fun y _ =>
          mul_nonneg (hμv_nn y) (Real.rpow_nonneg (layerZ_pos r l h θ hrl k sz' hsz' π' y).le θ)
        have hpref_nn : 0 ≤ Real.exp (-(w * v ^ 2 * (L₁ : ℝ))) * ∏ j : Fin L₁, Real.cosh (fld j) :=
          mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => (Real.cosh_pos _).le)
        have hrw : ∀ π', (term s π₀ π') ^ θ =
            Real.exp (-(θ * w * v ^ 2 * (L₁ : ℝ))) * (∏ j : Fin L₁, coshPow θ (fld j)) *
              (A π') ^ θ := fun π' => by
          rw [hfactor π₀ π', Real.mul_rpow hpref_nn (hA_nn π'),
            Real.mul_rpow (Real.exp_pos _).le (Finset.prod_nonneg fun j _ => (Real.cosh_pos _).le),
            ← Real.exp_mul,
            ← Real.finsetProd_rpow Finset.univ (fun j => Real.cosh (fld j)) (fun j _ => (Real.cosh_pos _).le)]
          congr 2; congr 1; ring
        simp_rw [hrw]
        rw [← Finset.mul_sum, mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le
          (Finset.prod_nonneg fun j _ => (coshPow_pos _ _).le))
        -- Apply Jensen to `A π'`.
        have hc_pos : (0 : ℝ) < (Fintype.card (SlotCfg r l k sz') : ℝ) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hjensen : (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ * ∑ π', (A π') ^ θ ≤
            ((Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ * ∑ π', A π') ^ θ := by
          have hc := Real.concaveOn_rpow hθ0.le hθ1
          have h := ConcaveOn.le_map_sum hc (t := (Finset.univ : Finset (SlotCfg r l k sz')))
            (w := fun _ => (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹) (p := A)
            (fun _ _ => inv_nonneg.mpr hc_pos.le)
            (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne'])
            (fun π' _ => hA_nn π')
          simpa [smul_eq_mul, Finset.mul_sum] using h
        refine hjensen.trans ?_
        rw [show Real.exp (θ * (layerR r l θ Fstar k sz' + θ * szNextR k sz' * kc * v ^ 2)) =
            (Real.exp (layerR r l θ Fstar k sz' + θ * szNextR k sz' * kc * v ^ 2)) ^ θ by
          rw [← Real.exp_mul, mul_comm]]
        apply Real.rpow_le_rpow
          (mul_nonneg (inv_nonneg.mpr hc_pos.le) (Finset.sum_nonneg fun π' _ => hA_nn π')) _ hθ0.le
        -- Swap sums and apply IH.
        dsimp [A]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        calc
          ∑ y ∈ Ys s, ∑ π' : SlotCfg r l k sz',
              (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ *
                (μv y * (layerZ r l h θ hrl k sz' hsz' π' y) ^ θ) ≤
              ∑ y ∈ Ys s, μv y *
                Real.exp (layerR r l θ Fstar k sz' + θ * szNextR k sz' * kc * v ^ 2) := by
            apply Finset.sum_le_sum; intro y hy
            rw [show ∑ π' : SlotCfg r l k sz', (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ *
                  (μv y * (layerZ r l h θ hrl k sz' hsz' π' y) ^ θ) =
                μv y * ((Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ *
                  ∑ π', (layerZ r l h θ hrl k sz' hsz' π' y) ^ θ) by
              simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro π' _; ring]
            apply mul_le_mul_of_nonneg_left _ (hμv_nn y)
            rw [show v = degMeanSign y from (hvs_eq s y hy).symm]
            exact mean_layerZ_rpow_le hrl hθ0 hθ1 hD0 hkc0 hbb2 k sz'
              (fun i => hsz_pos i.succ) hsz' (fun i => hsz_D i.succ) y
          _ ≤ 1 * Real.exp (layerR r l θ Fstar k sz' + θ * szNextR k sz' * kc * v ^ 2) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              ((Finset.sum_le_univ_sum_of_nonneg hμv_nn).trans_eq hμv_sum) (Real.exp_pos _).le
          _ = _ := one_mul _
      -- Outer average over `π₀` via `perm_avg_le_iid`.
      let cx : Fin M → Bool := fun p => x ⟨p.val / (r + l), Nat.div_lt_of_lt_mul p.isLt⟩
      set kx := (Finset.univ.filter fun i : Fin L₀ => x i = true).card
      have hcx_card : (Finset.univ.filter fun p : Fin M => cx p = true).card = (r + l) * kx := by
        rw [show (Finset.univ.filter fun p : Fin M => cx p = true).card =
            (Finset.univ.filter fun q : Fin (r + l) × Fin L₀ => x q.2 = true).card by
          apply Finset.card_bij (fun p _ => ⟨⟨p.val % (r + l), Nat.mod_lt _ hrl⟩,
            ⟨p.val / (r + l), Nat.div_lt_of_lt_mul p.isLt⟩⟩)
          · intro p hp; simpa [cx] using hp
          · intro p₁ _ p₂ _ heq
            have h1 : p₁.val % (r + l) = p₂.val % (r + l) := congrArg (fun q : Fin (r + l) × Fin L₀ => q.1.val) heq
            have h2 : p₁.val / (r + l) = p₂.val / (r + l) := congrArg (fun q : Fin (r + l) × Fin L₀ => q.2.val) heq
            have ha := Nat.div_add_mod p₁.val (r + l)
            have hb := Nat.div_add_mod p₂.val (r + l)
            rw [h1, h2] at ha; exact Fin.ext (by omega)
          · rintro ⟨a, b⟩ hq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
            have hdiv : (b.val * (r + l) + a.val) / (r + l) = b.val := by
              rw [mul_comm b.val (r + l), Nat.mul_add_div hrl, Nat.div_eq_of_lt a.isLt, add_zero]
            refine ⟨⟨b.val * (r + l) + a.val, by
              calc b.val * (r + l) + a.val < b.val * (r + l) + (r + l) := Nat.add_lt_add_left a.isLt _
                _ = (r + l) * (b.val + 1) := by ring
                _ ≤ (r + l) * L₀ := Nat.mul_le_mul_left _ b.isLt⟩, ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp only [cx]
              rw [show (⟨(b.val * (r + l) + a.val) / (r + l), _⟩ : Fin L₀) = b from Fin.ext hdiv]
              exact hq
            · apply Prod.ext <;> apply Fin.ext
              · simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.isLt]
              · exact hdiv]
        rw [show Finset.univ.filter (fun q : Fin (r + l) × Fin L₀ => x q.2 = true) =
            Finset.univ ×ˢ (Finset.univ.filter fun i : Fin L₀ => x i = true) by ext ⟨a, b⟩; simp,
          Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hu_eq : (2 * (((r + l) * kx : ℕ) : ℝ) - (M : ℝ)) / (M : ℝ) = u := by
        dsimp only [u, degMeanSign, M, L₀]; rw [degSignSum_eq_two_mul_card_sub]
        have h1 : (r : ℝ) + (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : r + l ≠ 0)
        have h2 : (L₀ : ℝ) ≠ 0 := by positivity
        have hkx : (Finset.univ.filter fun i : Fin (sz 0) => x i = true).card = kx := rfl
        rw [hkx]; push_cast; field_simp [h1, h2]
      let Φ : (Fin M → Bool) → ℝ := fun σ =>
        ∏ j : Fin L₁, coshPow θ (q * (∑ t : Fin r, degSign (σ ⟨r * j.val + t.val, by
          have : r * j.val + t.val < r * L₁ := by
            calc r * j.val + t.val < r * j.val + r := Nat.add_lt_add_left t.isLt _
              _ = r * (j.val + 1) := by ring
              _ ≤ r * L₁ := Nat.mul_le_mul_left r j.isLt
          exact lt_of_lt_of_le this (hsz 0)⟩)) + w * v)
      have hΦ_iid : ∑ σ : Fin M → Bool, (∏ p : Fin M, degSignProb u (σ p)) * Φ σ =
          polyP r q θ u (w * v) ^ L₁ := by
        let eM : (Fin L₁ × Fin r) ⊕ Fin (M - r * L₁) ≃ Fin M :=
          (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans
            (finSumFinEquiv.trans (finCongr (by rw [mul_comm L₁ r]; exact Nat.add_sub_of_le (hsz 0))))
        let eF : (((Fin L₁ × Fin r) → Bool) × (Fin (M - r * L₁) → Bool)) ≃ (Fin M → Bool) :=
          (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr eM (Equiv.refl Bool))
        rw [← Equiv.sum_comp eF, Fintype.sum_prod_type]
        have hsplit : ∀ (a : Fin L₁ × Fin r → Bool) (b : Fin (M - r * L₁) → Bool),
            (∏ p : Fin M, degSignProb u (eF (a, b) p)) * Φ (eF (a, b)) =
              ((∏ p : Fin L₁ × Fin r, degSignProb u (a p)) *
                ∏ j : Fin L₁, coshPow θ (q * (∑ t : Fin r, degSign (a (j, t))) + w * v)) *
              (∏ p : Fin (M - r * L₁), degSignProb u (b p)) := by
          intro a b
          have hp : ∏ p : Fin M, degSignProb u (eF (a, b) p) =
              (∏ p : Fin L₁ × Fin r, degSignProb u (a p)) *
                (∏ p : Fin (M - r * L₁), degSignProb u (b p)) := by
            rw [← Equiv.prod_comp eM, Fintype.prod_sum_type]
            congr 1 <;> (apply Finset.prod_congr rfl; intro p _; simp [eF])
          have hφ : Φ (eF (a, b)) =
              ∏ j : Fin L₁, coshPow θ (q * (∑ t : Fin r, degSign (a (j, t))) + w * v) := by
            dsimp only [Φ]; apply Finset.prod_congr rfl; intro j _; congr 2
            dsimp only [q]; congr 1
            apply Finset.sum_congr rfl; intro t _; congr 1
            have hidx : eM (Sum.inl (j, t)) = ⟨r * j.val + t.val, by
              have : r * j.val + t.val < r * L₁ := by
                calc r * j.val + t.val < r * j.val + r := Nat.add_lt_add_left t.isLt _
                  _ = r * (j.val + 1) := by ring
                  _ ≤ r * L₁ := Nat.mul_le_mul_left r j.isLt
              exact lt_of_lt_of_le this (hsz 0)⟩ := by
              ext; simp [eM, finProdFinEquiv, add_comm]
            rw [← hidx]; simp [eF]
          rw [hp, hφ]; ring
        simp_rw [hsplit, ← Finset.mul_sum, sum_prod_degSignProb, mul_one]
        let eC : (Fin L₁ → Fin r → Bool) ≃ (Fin L₁ × Fin r → Bool) := (Equiv.curry _ _ _).symm
        rw [← Equiv.sum_comp eC]
        have hfac2 : ∀ f : Fin L₁ → Fin r → Bool,
            (∏ p : Fin L₁ × Fin r, degSignProb u (eC f p)) *
              ∏ j : Fin L₁, coshPow θ (q * (∑ t : Fin r, degSign (eC f (j, t))) + w * v) =
            ∏ j : Fin L₁, (∏ t : Fin r, degSignProb u (f j t)) *
              coshPow θ (q * degSignSum (f j) + w * v) := fun f => by
          rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
          rfl
        rw [Finset.sum_congr rfl fun f _ => hfac2 f,
          ← Fintype.prod_sum (fun (_ : Fin L₁) (σ : Fin r → Bool) =>
            (∏ t : Fin r, degSignProb u (σ t)) * coshPow θ (q * degSignSum σ + w * v)),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rfl
      have hperm := perm_avg_le_iid hM_pos cx hcx_card (Φ := Φ)
        (fun σ => Finset.prod_nonneg fun j _ => (coshPow_pos _ _).le)
      dsimp only at hperm
      rw [hu_eq, hΦ_iid] at hperm
      have hP_exp : polyP r q θ u (w * v) ^ L₁ = Real.exp (θ * (L₁ : ℝ) * freeF r q θ u (w * v)) := by
        have hpp : 0 < polyP r q θ u (w * v) := polyP_pos hu_mem.1 hu_mem.2
        rw [freeF, ← Real.exp_log (pow_pos hpp L₁), Real.log_pow]
        congr 1; field_simp [hθ0.ne']
      rw [hP_exp] at hperm
      have houter : (M.factorial : ℝ)⁻¹ * ∑ π₀ : Equiv.Perm (Fin M),
            (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ * ∑ π' : SlotCfg r l k sz',
              (term s π₀ π') ^ θ ≤
          Real.exp (-(θ * w * v ^ 2 * (L₁ : ℝ))) *
            Real.exp (θ * (layerR r l θ Fstar k sz' + θ * szNextR k sz' * kc * v ^ 2)) *
            ((M : ℝ) + 1) * Real.exp (θ * (L₁ : ℝ) * freeF r q θ u (w * v)) := by
        calc
          _ ≤ (M.factorial : ℝ)⁻¹ * ∑ π₀ : Equiv.Perm (Fin M),
                Real.exp (-(θ * w * v ^ 2 * (L₁ : ℝ))) * Φ (fun p => cx (π₀ p)) *
                  Real.exp (θ * (layerR r l θ Fstar k sz' + θ * szNextR k sz' * kc * v ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π₀ _ => hinner π₀) (by positivity)
          _ = Real.exp (-(θ * w * v ^ 2 * (L₁ : ℝ))) *
                Real.exp (θ * (layerR r l θ Fstar k sz' + θ * szNextR k sz' * kc * v ^ 2)) *
                ((M.factorial : ℝ)⁻¹ * ∑ π₀ : Equiv.Perm (Fin M), Φ (fun p => cx (π₀ p))) := by
            simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro π₀ _; ring
          _ ≤ _ := by
            rw [mul_assoc _ ((M : ℝ) + 1)]
            exact mul_le_mul_of_nonneg_left hperm (by positivity)
      refine houter.trans ?_
      rw [show Real.exp (-(θ * w * v ^ 2 * (L₁ : ℝ))) *
            Real.exp (θ * (layerR r l θ Fstar k sz' + θ * szNextR k sz' * kc * v ^ 2)) *
            ((M : ℝ) + 1) * Real.exp (θ * (L₁ : ℝ) * freeF r q θ u (w * v)) =
          ((M : ℝ) + 1) * Real.exp (θ * (L₁ : ℝ) * (freeF r q θ u (w * v) - w * v ^ 2) +
            θ * layerR r l θ Fstar k sz' + θ ^ 2 * szNextR k sz' * kc * v ^ 2) by
        rw [mul_comm _ ((M : ℝ) + 1), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      have hquad : freeF r q θ u (w * v) - w * v ^ 2 ≤ Fstar + kc * u ^ 2 - D * kc * v ^ 2 :=
        hbb2 u v hu_mem.1 hu_mem.2
      have hnext : θ * szNextR k sz' ≤ D * (L₁ : ℝ) := by
        cases k with
        | zero => simp [szNextR]; positivity
        | succ k' => exact hsz_D (Fin.succ 0)
      have hm1 := mul_le_mul_of_nonneg_left hquad (mul_nonneg hθ0.le (Nat.cast_nonneg (α := ℝ) L₁))
      have hm2 := mul_le_mul_of_nonneg_right hnext (mul_nonneg hθ0.le (mul_nonneg hkc0 (sq_nonneg v)))
      linarith only [hm1, hm2,
        show θ ^ 2 * szNextR k sz' * kc * v ^ 2 = θ * szNextR k sz' * (θ * (kc * v ^ 2)) by ring,
        show D * (L₁ : ℝ) * (θ * (kc * v ^ 2)) = θ * (L₁ : ℝ) * (D * kc * v ^ 2) by ring]
    -- Sum over `s : Fin (L₁ + 1)`.
    have hcard_cfg : (Fintype.card (SlotCfg r l (k + 1) sz) : ℝ) =
        (M.factorial : ℝ) * (Fintype.card (SlotCfg r l k sz') : ℝ) := by
      rw [Fintype.card_congr splitCfgEquiv, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
      push_cast; rfl
    calc
      (Fintype.card (SlotCfg r l (k + 1) sz) : ℝ)⁻¹ *
          ∑ π : SlotCfg r l (k + 1) sz, (layerZ r l h θ hrl (k + 1) sz hsz π x) ^ θ =
          (M.factorial : ℝ)⁻¹ * ∑ π₀ : Equiv.Perm (Fin M),
            (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ * ∑ π' : SlotCfg r l k sz',
              (∑ s : Fin (L₁ + 1), term s π₀ π') ^ θ := by
        rw [← Equiv.sum_comp splitCfgEquiv.symm, Fintype.sum_prod_type, hcard_cfg]
        simp_rw [hsplit_Z, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro π₀ _
        apply Finset.sum_congr rfl; intro π' _
        rw [mul_inv]; ring
      _ ≤ ∑ s : Fin (L₁ + 1), (M.factorial : ℝ)⁻¹ * ∑ π₀ : Equiv.Perm (Fin M),
            (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ * ∑ π' : SlotCfg r l k sz',
              (term s π₀ π') ^ θ := by
        have h1 : ∀ π₀ π', (∑ s : Fin (L₁ + 1), term s π₀ π') ^ θ ≤
            ∑ s : Fin (L₁ + 1), (term s π₀ π') ^ θ := fun π₀ π' =>
          rpow_sum_le_sum_rpow Finset.univ (fun s _ => hterm_nn s π₀ π') hθ0 hθ1
        calc
          _ ≤ (M.factorial : ℝ)⁻¹ * ∑ π₀, (Fintype.card (SlotCfg r l k sz') : ℝ)⁻¹ *
                ∑ π', ∑ s : Fin (L₁ + 1), (term s π₀ π') ^ θ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π₀ _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π' _ => h1 π₀ π') (by positivity))
              (by positivity)
          _ = _ := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_congr rfl fun π₀ _ => Finset.sum_comm, Finset.sum_comm]
      _ ≤ ((L₁ : ℝ) + 1) * (((M : ℝ) + 1) * Real.exp (θ * (L₁ : ℝ) * Fstar +
            θ * layerR r l θ Fstar k sz' + θ * (L₁ : ℝ) * kc * u ^ 2)) := by
        calc
          _ ≤ ∑ _s : Fin (L₁ + 1), (((M : ℝ) + 1) * Real.exp (θ * (L₁ : ℝ) * Fstar +
                θ * layerR r l θ Fstar k sz' + θ * (L₁ : ℝ) * kc * u ^ 2)) :=
            Finset.sum_le_sum fun s _ => hterm_avg s
          _ = _ := by simp [Nat.cast_add]
      _ = Real.exp (layerR r l θ Fstar (k + 1) sz + θ * szNextR (k + 1) sz * kc * u ^ 2) := by
        dsimp only [layerR, szNextR, M, L₁, L₀]
        simp only [Real.exp_add]
        rw [Real.exp_log (by positivity : (0 : ℝ) < (((r + l) * sz 0 : ℕ) : ℝ) + 1),
          Real.exp_log (by positivity : (0 : ℝ) < (sz 1 : ℝ) + 1)]
        ring

private lemma layerR_eq_sum (r l : ℕ) (θ Fstar : ℝ) :
    ∀ (k : ℕ) (sz : Fin (k + 1) → ℕ),
      layerR r l θ Fstar k sz =
        Fstar * (∑ i : Fin k, θ ^ (i.val + 1) * (sz i.succ : ℝ)) +
          ∑ i : Fin k, θ ^ i.val * (Real.log ((((r + l) * sz i.castSucc : ℕ) : ℝ) + 1) +
            Real.log ((sz i.succ : ℝ) + 1))
  | 0, _ => by simp [layerR]
  | k + 1, sz => by
    rw [layerR, layerR_eq_sum r l θ Fstar k (fun i => sz i.succ),
      Fin.sum_univ_succ (n := k), Fin.sum_univ_succ (n := k)]
    simp only [Fin.val_zero, zero_add, pow_zero, one_mul, Fin.succ_zero_eq_one,
      Fin.castSucc_zero, Fin.val_succ, pow_succ']
    rw [mul_add, mul_add]
    have h1 : θ * (Fstar * ∑ i : Fin k, θ * θ ^ i.val * (sz i.succ.succ : ℝ)) =
        Fstar * ∑ i : Fin k, θ * (θ * θ ^ i.val) * (sz i.succ.succ : ℝ) := by
      simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    have h2 : θ * ∑ i : Fin k, θ ^ i.val * (Real.log ((((r + l) * sz i.castSucc.succ : ℕ) : ℝ) + 1) +
          Real.log ((sz i.succ.succ : ℝ) + 1)) =
        ∑ i : Fin k, θ * θ ^ i.val * (Real.log ((((r + l) * sz i.castSucc.succ : ℕ) : ℝ) + 1) +
          Real.log ((sz i.succ.succ : ℝ) + 1)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [mul_assoc]
    rw [h1, h2]
    simp only [Fin.succ_castSucc]
    ring

/-- `(BB5)`: Upper bound on the expected root partition function `mean_π (rootZ π)`. -/
private lemma mean_rootZ_le {r l d : ℕ} (hd : 1 ≤ d) (hrl : 1 ≤ r + l) {h θ D w kc : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hD0 : 0 ≤ D) (hkc0 : 0 ≤ kc)
    (hbb2 : ∀ u v : ℝ, -1 ≤ u → u ≤ 1 →
      freeF r (h / (r : ℝ)) θ u (w * v) - w * v ^ 2 ≤
        freeF r (h / (r : ℝ)) θ 0 0 + kc * u ^ 2 - D * kc * v ^ 2)
    (sz : Fin (d + 1) → ℕ)
    (hsz_pos : ∀ i : Fin (d + 1), 1 ≤ sz i)
    (hsz : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc)
    (hsz_D : ∀ i : Fin d, θ * (sz i.succ : ℝ) ≤ D * (sz i.castSucc : ℝ)) :
    let Vwt : ℝ := ∑ i : Fin (d + 1), θ ^ i.val * (sz i : ℝ)
    (Fintype.card (SlotCfg r l d sz) : ℝ)⁻¹ * ∑ π : SlotCfg r l d sz, rootZ r l h θ hrl d sz hsz π ≤
      Real.exp (freeF r (h / (r : ℝ)) θ 0 0 * (Vwt - (sz 0 : ℝ)) + D * kc * (sz 0 : ℝ) +
        ∑ i : Fin d, θ ^ i.val * (Real.log ((((r + l) * sz i.castSucc : ℕ) : ℝ) + 1) +
          Real.log ((sz i.succ : ℝ) + 1))) := by
  intro Vwt
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
  have hswap : (Fintype.card (SlotCfg r l (k + 1) sz) : ℝ)⁻¹ *
        ∑ π : SlotCfg r l (k + 1) sz, rootZ r l h θ hrl (k + 1) sz hsz π =
      (2 : ℝ)⁻¹ ^ sz 0 * ∑ x : Fin (sz 0) → Bool,
        (Fintype.card (SlotCfg r l (k + 1) sz) : ℝ)⁻¹ *
          ∑ π : SlotCfg r l (k + 1) sz, (layerZ r l h θ hrl (k + 1) sz hsz π x) ^ θ := by
    dsimp [rootZ]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro π _; ring
  rw [hswap]
  have hVsub : Vwt - (sz 0 : ℝ) = ∑ i : Fin (k + 1), θ ^ (i.val + 1) * (sz i.succ : ℝ) := by
    dsimp [Vwt]; rw [Fin.sum_univ_succ]; simp
  set E := freeF r (h / (r : ℝ)) θ 0 0 * (Vwt - (sz 0 : ℝ)) + D * kc * (sz 0 : ℝ) +
    ∑ i : Fin (k + 1), θ ^ i.val * (Real.log ((((r + l) * sz i.castSucc : ℕ) : ℝ) + 1) +
      Real.log ((sz i.succ : ℝ) + 1))
  have hx_le : ∀ x : Fin (sz 0) → Bool,
      (Fintype.card (SlotCfg r l (k + 1) sz) : ℝ)⁻¹ *
        ∑ π : SlotCfg r l (k + 1) sz, (layerZ r l h θ hrl (k + 1) sz hsz π x) ^ θ ≤ Real.exp E := by
    intro x
    refine (mean_layerZ_rpow_le hrl hθ0 hθ1 hD0 hkc0 hbb2 (k + 1) sz hsz_pos hsz hsz_D x).trans ?_
    apply Real.exp_le_exp.mpr
    rw [layerR_eq_sum, szNextR, ← hVsub]
    have hsq := degMeanSign_sq_le_one x
    have hD1 : θ * (sz 1 : ℝ) ≤ D * (sz 0 : ℝ) := hsz_D 0
    have h1 : θ * (sz 1 : ℝ) * kc * degMeanSign x ^ 2 ≤ θ * (sz 1 : ℝ) * kc := by
      have hm := mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (mul_nonneg hθ0.le (Nat.cast_nonneg (α := ℝ) (sz 1))) hkc0)
      linarith only [hm]
    have h2 : θ * (sz 1 : ℝ) * kc ≤ D * kc * (sz 0 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hD1 hkc0
      linarith only [hm]
    dsimp only [E]; linarith only [h1, h2]
  calc
    (2 : ℝ)⁻¹ ^ sz 0 * ∑ x : Fin (sz 0) → Bool, _ ≤
        (2 : ℝ)⁻¹ ^ sz 0 * ∑ _x : Fin (sz 0) → Bool, Real.exp E :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hx_le x) (by positivity)
    _ = Real.exp E := by
      simp [Finset.sum_const, nsmul_eq_mul, inv_pow]

end PartitionFunction


/-! ### Part 4: Balanced layers, short-cycle count & switching (§4.4–4.5) -/

section BalancedAndSwitching

/-- Layer sizes `L_0, L_1, ...` with `L_{i+1} = ⌊((r + l) / r) * L_i⌋`. -/
private def layerSz (r l L₀ : ℕ) : ℕ → ℕ
  | 0 => L₀
  | i + 1 => ((r + l) * layerSz r l L₀ i) / r

private lemma layerSz_mul_le (r l L₀ i : ℕ) :
    r * layerSz r l L₀ (i + 1) ≤ (r + l) * layerSz r l L₀ i :=
  Nat.mul_div_le _ _

private lemma layerSz_mul_gt {r : ℕ} (hr : 1 ≤ r) (l L₀ i : ℕ) :
    (r + l) * layerSz r l L₀ i < r * layerSz r l L₀ (i + 1) + r := by
  have := Nat.div_add_mod ((r + l) * layerSz r l L₀ i) r
  have hm := Nat.mod_lt ((r + l) * layerSz r l L₀ i) hr
  dsimp [layerSz]; omega

private lemma layerSz_mono_step {r : ℕ} (hr : 1 ≤ r) (l L₀ i : ℕ) :
    layerSz r l L₀ i ≤ layerSz r l L₀ (i + 1) := by
  have h := layerSz_mul_gt hr l L₀ i
  have hle : r * layerSz r l L₀ i ≤ (r + l) * layerSz r l L₀ i :=
    Nat.mul_le_mul_right _ (Nat.le_add_right r l)
  by_contra hlt; push Not at hlt
  have : r * layerSz r l L₀ (i + 1) + r ≤ r * layerSz r l L₀ i := by
    calc r * layerSz r l L₀ (i + 1) + r = r * (layerSz r l L₀ (i + 1) + 1) := by ring
      _ ≤ r * layerSz r l L₀ i := Nat.mul_le_mul_left r hlt
  omega

private lemma layerSz_ge_base {r : ℕ} (hr : 1 ≤ r) (l L₀ i : ℕ) :
    L₀ ≤ layerSz r l L₀ i := by
  induction i with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (layerSz_mono_step hr l L₀ k)

private lemma layerSz_le_two_mul {r l : ℕ} (hlr : l ≤ r) (L₀ i : ℕ) :
    layerSz r l L₀ (i + 1) ≤ 2 * layerSz r l L₀ i := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [layerSz]
  · have h1 := layerSz_mul_le r l L₀ i
    have h2 : (r + l) * layerSz r l L₀ i ≤ r * (2 * layerSz r l L₀ i) := by
      rw [show r * (2 * layerSz r l L₀ i) = (2 * r) * layerSz r l L₀ i by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left (h1.trans h2) hr

private lemma layerSz_le_B_pow {r l : ℕ} (hr : 1 ≤ r) (L₀ i : ℕ) :
    (layerSz r l L₀ i : ℝ) ≤ (((r : ℝ) + (l : ℝ)) / (r : ℝ)) ^ i * (L₀ : ℝ) := by
  induction i with
  | zero => simp [layerSz]
  | succ k ih =>
    have hrr : (0 : ℝ) < (r : ℝ) := by positivity
    have hB0 : (0 : ℝ) ≤ ((r : ℝ) + (l : ℝ)) / (r : ℝ) := by positivity
    have h1 : (r : ℝ) * (layerSz r l L₀ (k + 1) : ℝ) ≤
        ((r : ℝ) + (l : ℝ)) * (layerSz r l L₀ k : ℝ) := by
      exact_mod_cast layerSz_mul_le r l L₀ k
    have h2 : (layerSz r l L₀ (k + 1) : ℝ) ≤
        (((r : ℝ) + (l : ℝ)) / (r : ℝ)) * (layerSz r l L₀ k : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hrr]; linarith
    calc
      (layerSz r l L₀ (k + 1) : ℝ) ≤ _ := h2
      _ ≤ (((r : ℝ) + (l : ℝ)) / (r : ℝ)) *
            ((((r : ℝ) + (l : ℝ)) / (r : ℝ)) ^ k * (L₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left ih hB0
      _ = _ := by rw [pow_succ', mul_assoc]

private lemma layerSz_theta_le {r l : ℕ} (hr : 1 ≤ r) {D : ℝ} (hD0 : 0 ≤ D) (L₀ i : ℕ) :
    let B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
    (D / B) * (layerSz r l L₀ (i + 1) : ℝ) ≤ D * (layerSz r l L₀ i : ℝ) := by
  intro B
  have hrr : (0 : ℝ) < (r : ℝ) := by positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  have h1 : (layerSz r l L₀ (i + 1) : ℝ) ≤ B * (layerSz r l L₀ i : ℝ) := by
    have : (r : ℝ) * (layerSz r l L₀ (i + 1) : ℝ) ≤
        ((r : ℝ) + (l : ℝ)) * (layerSz r l L₀ i : ℝ) := by
      exact_mod_cast layerSz_mul_le r l L₀ i
    dsimp [B]; rw [div_mul_eq_mul_div, le_div_iff₀ hrr]; linarith
  have := mul_le_mul_of_nonneg_left h1 (div_nonneg hD0 hB0.le)
  rwa [show D / B * (B * (layerSz r l L₀ i : ℝ)) = D * (layerSz r l L₀ i : ℝ) by
    field_simp [hB0.ne']] at this

private lemma layerSz_theta_ge {r l : ℕ} (hr : 1 ≤ r) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {L₀ : ℕ} (hL₀ : 2 ≤ τ * ((l : ℝ) / ((r : ℝ) + (l : ℝ))) * (L₀ : ℝ)) (i : ℕ) :
    let ξ : ℝ := (l : ℝ) / ((r : ℝ) + (l : ℝ))
    let B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
    let θ : ℝ := (1 + τ * ξ) / B
    (1 + τ * ξ / 2) ^ i * (L₀ : ℝ) ≤ θ ^ i * (layerSz r l L₀ i : ℝ) := by
  intro ξ B θ
  have hrr : (0 : ℝ) < (r : ℝ) := by positivity
  have hξ0 : 0 ≤ ξ := by dsimp [ξ]; positivity
  have hB0 : 0 < B := by dsimp [B]; positivity
  have hθ0 : 0 < θ := div_pos (by nlinarith) hB0
  have hθ1 : θ ≤ 1 := by
    have h1 : 1 - θ = (1 - τ) * ξ + τ * ξ ^ 2 := by
      dsimp [θ, B, ξ]; have hrl : (r : ℝ) + (l : ℝ) ≠ 0 := by positivity
      field_simp [hrr.ne', hrl]; ring
    nlinarith [sq_nonneg ξ]
  induction i with
  | zero => simp [layerSz]
  | succ k ih =>
    have hLi : (L₀ : ℝ) ≤ (layerSz r l L₀ k : ℝ) := by exact_mod_cast layerSz_ge_base hr l L₀ k
    have hgt : ((r : ℝ) + (l : ℝ)) * (layerSz r l L₀ k : ℝ) <
        (r : ℝ) * (layerSz r l L₀ (k + 1) : ℝ) + (r : ℝ) := by
      exact_mod_cast layerSz_mul_gt hr l L₀ k
    have hstep1 : B * (layerSz r l L₀ k : ℝ) - 1 < (layerSz r l L₀ (k + 1) : ℝ) := by
      dsimp [B]; rw [div_mul_eq_mul_div, sub_lt_iff_lt_add, div_lt_iff₀ hrr]; linarith
    have hstep2 : (1 + τ * ξ) * (layerSz r l L₀ k : ℝ) - θ ≤ θ * (layerSz r l L₀ (k + 1) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hstep1.le hθ0.le
      have hθB : θ * (B * (layerSz r l L₀ k : ℝ)) = (1 + τ * ξ) * (layerSz r l L₀ k : ℝ) := by
        dsimp [θ]; field_simp [hB0.ne']
      linarith
    have h2le : 2 ≤ τ * ξ * (layerSz r l L₀ k : ℝ) :=
      hL₀.trans (mul_le_mul_of_nonneg_left hLi (mul_nonneg hτ0.le hξ0))
    have hstep : (1 + τ * ξ / 2) * (layerSz r l L₀ k : ℝ) ≤ θ * (layerSz r l L₀ (k + 1) : ℝ) := by
      linarith
    calc
      (1 + τ * ξ / 2) ^ (k + 1) * (L₀ : ℝ) =
          (1 + τ * ξ / 2) * ((1 + τ * ξ / 2) ^ k * (L₀ : ℝ)) := by rw [pow_succ', mul_assoc]
      _ ≤ (1 + τ * ξ / 2) * (θ ^ k * (layerSz r l L₀ k : ℝ)) :=
        mul_le_mul_of_nonneg_left ih (by nlinarith)
      _ = θ ^ k * ((1 + τ * ξ / 2) * (layerSz r l L₀ k : ℝ)) := by ring
      _ ≤ θ ^ k * (θ * (layerSz r l L₀ (k + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg hθ0.le k)
      _ = θ ^ (k + 1) * (layerSz r l L₀ (k + 1) : ℝ) := by rw [pow_succ, mul_assoc]

/-- Helper: choice of minimal depth `d` and polynomial bounds on `B ^ d` and `d`. -/
private lemma balanced_depth_bounds {τ δ : ℝ} {A CB Cd r l : ℕ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10 ^ 6)
    (hA_ge : 8 / τ ≤ (A : ℝ)) (hCB_ge : 2 * (200 / δ) ^ A ≤ (CB : ℝ))
    (hCd_ge : 8 / τ * (200 / δ + 3) + 1 ≤ (Cd : ℝ))
    (hr : 2 ≤ r) (hl1 : 1 ≤ l) (hlr : l ≤ r) :
    let ξ : ℝ := (l : ℝ) / ((r : ℝ) + (l : ℝ))
    let B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
    let lam : ℝ := δ * ξ / (r : ℝ) ^ 2
    ∃ d : ℕ, 1 ≤ d ∧
      100 / lam ≤ (1 + τ * ξ / 2) ^ d ∧
      B ^ d ≤ (CB : ℝ) * (r : ℝ) ^ (3 * A) ∧
      d ≤ Cd * r ^ 2 := by
  classical
  intro ξ B lam
  have hrr : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrr]
  have hlr' : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
  have hl1' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hrl0 : (0 : ℝ) < (r : ℝ) + (l : ℝ) := by linarith only [hrr, hl1']
  have hξ_lo : 1 / (2 * (r : ℝ)) ≤ ξ := by
    dsimp only [ξ]; rw [div_le_div_iff₀ (by positivity) hrl0]
    have hmul : (r : ℝ) ≤ (l : ℝ) * (r : ℝ) := le_mul_of_one_le_left hrr0.le hl1'
    linarith only [hmul, hlr']
  have hξ_hi : ξ ≤ 1 / 2 := by
    dsimp only [ξ]; rw [div_le_div_iff₀ hrl0 (by norm_num)]; linarith only [hlr']
  have hξ0 : 0 < ξ := by dsimp only [ξ]; positivity
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  have hlam_inv : 100 / lam ≤ 200 / δ * (r : ℝ) ^ 3 := by
    dsimp only [lam]
    rw [div_div_eq_mul_div, div_le_iff₀ (mul_pos hδ0 hξ0)]
    have h1 : 1 ≤ 2 * (r : ℝ) * ξ := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))).mp hξ_lo
      linarith only [this, mul_comm ξ (2 * (r : ℝ))]
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 100 * (r : ℝ) ^ 2 by positivity)
    have h3 : 200 / δ * (r : ℝ) ^ 3 * (δ * ξ) = 100 * (r : ℝ) ^ 2 * (2 * (r : ℝ) * ξ) := by
      field_simp [hδ0.ne']; ring
    linarith only [h2, h3]
  have h1x_ge : Real.exp (τ * ξ / 4) ≤ 1 + τ * ξ / 2 := by
    have hy0 : 0 ≤ τ * ξ / 2 := by positivity
    have hy1 : τ * ξ / 2 ≤ 1 := by
      have := mul_le_mul hτ1 hξ_hi hξ0.le (by norm_num)
      linarith only [this]
    simpa [show τ * ξ / 2 / 2 = τ * ξ / 4 by ring] using exp_half_le_one_add hy0 hy1
  have h1x_pos : 0 < τ * ξ / 2 := by positivity
  have hex_d : ∃ n : ℕ, 100 / lam ≤ (1 + τ * ξ / 2) ^ n := by
    refine ⟨Nat.ceil (100 / lam / (τ * ξ / 2)), ?_⟩
    have hc : 100 / lam ≤ ((Nat.ceil (100 / lam / (τ * ξ / 2)) : ℕ) : ℝ) * (τ * ξ / 2) :=
      (div_le_iff₀ h1x_pos).mp (Nat.le_ceil _)
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ τ * ξ / 2 by linarith only [h1x_pos])
      (Nat.ceil (100 / lam / (τ * ξ / 2)))
    linarith only [hc, hb]
  let d := Nat.find hex_d
  have hd_spec : 100 / lam ≤ (1 + τ * ξ / 2) ^ d := Nat.find_spec hex_d
  have hlam_lt1 : lam < 1 := by
    dsimp only [lam]; rw [div_lt_one (sq_pos_of_pos hrr0)]
    have h1 := mul_le_mul hδ1 hξ_hi hξ0.le (by norm_num)
    have h2 : (4 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hrr]
    linarith only [h1, h2]
  have hd_pos : 1 ≤ d := by
    by_contra hz
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero, div_le_one hlam_pos] at hd_spec
    linarith only [hd_spec, hlam_lt1]
  have hd_prev : (1 + τ * ξ / 2) ^ (d - 1) < 100 / lam :=
    not_le.mp (Nat.find_min hex_d (show d - 1 < d by omega))
  have hexp_prev : Real.exp (τ * ξ / 4 * ((d - 1 : ℕ) : ℝ)) ≤ 200 / δ * (r : ℝ) ^ 3 := by
    calc
      Real.exp (τ * ξ / 4 * ((d - 1 : ℕ) : ℝ)) = Real.exp (τ * ξ / 4) ^ (d - 1) := by
        rw [mul_comm, Real.exp_nat_mul]
      _ ≤ (1 + τ * ξ / 2) ^ (d - 1) := pow_le_pow_left₀ (Real.exp_pos _).le h1x_ge _
      _ ≤ 200 / δ * (r : ℝ) ^ 3 := hd_prev.le.trans hlam_inv
  have hB_le_exp : B ≤ Real.exp (2 * ξ) := by
    have h1 : B = 1 + ξ / (1 - ξ) := by
      dsimp only [B, ξ]; field_simp [hrr0.ne', hrl0.ne']; ring
    have h2 : ξ / (1 - ξ) ≤ 2 * ξ := by
      rw [div_le_iff₀ (by linarith only [hξ_hi])]; nlinarith only [hξ0, hξ_hi]
    linarith only [h1, h2, Real.add_one_le_exp (2 * ξ)]
  have hB_le_2 : B ≤ 2 := by dsimp only [B]; rw [div_le_iff₀ hrr0]; linarith only [hlr']
  have hT_ge1 : 1 ≤ 200 / δ * (r : ℝ) ^ 3 := by
    have h1 : 1 ≤ 200 / δ := by rw [one_le_div hδ0]; linarith only [hδ1]
    have h2 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith only [hrr])
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hlog : τ * ξ / 4 * ((d - 1 : ℕ) : ℝ) ≤ Real.log (200 / δ * (r : ℝ) ^ 3) :=
    (Real.le_log_iff_exp_le (by linarith only [hT_ge1])).mpr hexp_prev
  have hBd_le : B ^ d ≤ (CB : ℝ) * (r : ℝ) ^ (3 * A) := by
    have h2ξ : 2 * ξ * ((d - 1 : ℕ) : ℝ) ≤ (A : ℝ) * Real.log (200 / δ * (r : ℝ) ^ 3) := by
      have h1 : 2 * ξ * ((d - 1 : ℕ) : ℝ) = (8 / τ) * (τ * ξ / 4 * ((d - 1 : ℕ) : ℝ)) := by
        field_simp [hτ0.ne']; ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
        (mul_le_mul_of_nonneg_right hA_ge (Real.log_nonneg hT_ge1))
    have hprev : B ^ (d - 1) ≤ (200 / δ * (r : ℝ) ^ 3) ^ A := by
      calc
        B ^ (d - 1) ≤ Real.exp (2 * ξ) ^ (d - 1) := pow_le_pow_left₀ (by dsimp only [B]; positivity) hB_le_exp _
        _ = Real.exp (2 * ξ * ((d - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp ((A : ℝ) * Real.log (200 / δ * (r : ℝ) ^ 3)) := Real.exp_le_exp.mpr h2ξ
        _ = (200 / δ * (r : ℝ) ^ 3) ^ A := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hT_ge1])]
    calc
      B ^ d = B * B ^ (d - 1) := by conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      _ ≤ 2 * (200 / δ * (r : ℝ) ^ 3) ^ A := mul_le_mul hB_le_2 hprev (by positivity) (by norm_num)
      _ = 2 * (200 / δ) ^ A * (r : ℝ) ^ (3 * A) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (CB : ℝ) * (r : ℝ) ^ (3 * A) := mul_le_mul_of_nonneg_right hCB_ge (by positivity)
  have hd_le : d ≤ Cd * r ^ 2 := by
    have hlog_ub : Real.log (200 / δ * (r : ℝ) ^ 3) ≤ (200 / δ + 3) * (r : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (200 / δ) ≤ 200 / δ :=
        le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith only)
      have h2 : Real.log (r : ℝ) ≤ (r : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos hrr0) (by linarith only)
      have h3 : 200 / δ ≤ 200 / δ * (r : ℝ) := le_mul_of_one_le_right (by positivity) (by linarith only [hrr])
      push_cast; linarith only [h1, h2, h3]
    have hd1 : ((d - 1 : ℕ) : ℝ) ≤ (8 / τ * (200 / δ + 3)) * (r : ℝ) ^ 2 := by
      have h1 : ((d - 1 : ℕ) : ℝ) ≤ (200 / δ + 3) * (r : ℝ) / (τ * ξ / 4) :=
        (le_div_iff₀' (show 0 < τ * ξ / 4 by positivity)).mpr (hlog.trans hlog_ub)
      have hinv : 1 / (τ * ξ / 4) ≤ 8 * (r : ℝ) / τ := by
        rw [div_le_div_iff₀ (by positivity) hτ0]
        have hξm : 1 ≤ 2 * (r : ℝ) * ξ := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))).mp hξ_lo
          linarith only [this, mul_comm ξ (2 * (r : ℝ))]
        have := mul_le_mul_of_nonneg_left hξm hτ0.le
        linarith only [this]
      calc
        ((d - 1 : ℕ) : ℝ) ≤ (1 / (τ * ξ / 4)) * ((200 / δ + 3) * (r : ℝ)) := by
          rw [one_div_mul_eq_div]; exact h1
        _ ≤ (8 * (r : ℝ) / τ) * ((200 / δ + 3) * (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = (8 / τ * (200 / δ + 3)) * (r : ℝ) ^ 2 := by ring
    have hdr : (d : ℝ) ≤ (Cd : ℝ) * (r : ℝ) ^ 2 := by
      rw [Nat.cast_sub hd_pos, Nat.cast_one] at hd1
      have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := one_le_pow₀ (by linarith only [hrr])
      have hm := mul_le_mul_of_nonneg_right hCd_ge (sq_nonneg (r : ℝ))
      linarith only [hd1, hr2, hm]
    exact_mod_cast hdr
  exact ⟨d, hd_pos, hd_spec, hBd_le, hd_le⟩

/-- Helper: logarithmic permutation-factor sum is bounded by `L₀`. -/
private lemma balanced_log_sum_le {A CB Cd K₀ r g l d : ℕ} {θ : ℝ}
    (hCB1 : 1 ≤ CB) (hK₀_100 : 100 ≤ K₀) (hK₀_A : 3 * A + 10 ≤ K₀)
    (hK₀_C : 100 * Cd * (9 * CB ^ 2 + 1) ≤ K₀)
    (hr : 2 ≤ r) (hg : 3 ≤ g) (hlr : l ≤ r)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hBd_le : (((r : ℝ) + (l : ℝ)) / (r : ℝ)) ^ d ≤ (CB : ℝ) * (r : ℝ) ^ (3 * A))
    (hd_le : d ≤ Cd * r ^ 2) :
    let L₀ : ℕ := (K₀ * r) ^ (K₀ * g)
    Real.log 4 + ∑ i : Fin d, θ ^ i.val *
        (Real.log ((((r + l) * layerSz r l L₀ i.val : ℕ) : ℝ) + 1) +
          Real.log ((layerSz r l L₀ (i.val + 1) : ℝ) + 1)) ≤ (L₀ : ℝ) := by
  intro L₀
  have hrr : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrr]
  have hlr' : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
  have hCB1r : (1 : ℝ) ≤ (CB : ℝ) := by exact_mod_cast hCB1
  have hL₀_1 : 1 ≤ L₀ := Nat.one_le_pow _ _ (by nlinarith only [hK₀_100, hr])
  have hL₀_pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_1
  have hB1 : 1 ≤ ((r : ℝ) + (l : ℝ)) / (r : ℝ) := by
    rw [one_le_div hrr0]; linarith only [Nat.cast_nonneg (α := ℝ) l]
  have hterm : ∀ i : Fin d, θ ^ i.val *
      (Real.log ((((r + l) * layerSz r l L₀ i.val : ℕ) : ℝ) + 1) +
        Real.log ((layerSz r l L₀ (i.val + 1) : ℝ) + 1)) ≤
      9 * (CB : ℝ) ^ 2 * (r : ℝ) ^ (6 * A + 1) + 2 * (K₀ : ℝ) ^ 2 * (g : ℝ) * (r : ℝ) := by
    intro i
    have hLi : (layerSz r l L₀ i.val : ℝ) ≤ (CB : ℝ) * (r : ℝ) ^ (3 * A) * (L₀ : ℝ) :=
      (layerSz_le_B_pow (by omega) L₀ i.val).trans <|
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 i.isLt.le) hL₀_pos.le).trans <|
          mul_le_mul_of_nonneg_right hBd_le hL₀_pos.le
    have hLi1 : (layerSz r l L₀ (i.val + 1) : ℝ) ≤ (CB : ℝ) * (r : ℝ) ^ (3 * A) * (L₀ : ℝ) :=
      (layerSz_le_B_pow (by omega) L₀ (i.val + 1)).trans <|
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 i.isLt) hL₀_pos.le).trans <|
          mul_le_mul_of_nonneg_right hBd_le hL₀_pos.le
    have hC1 : (1 : ℝ) ≤ (CB : ℝ) * (r : ℝ) ^ (3 * A) * (L₀ : ℝ) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hCB1r (one_le_pow₀ (by linarith only [hrr])))
        (by exact_mod_cast hL₀_1)
    have hM_le : (((r + l) * layerSz r l L₀ i.val : ℕ) : ℝ) + 1 ≤
        3 * (r : ℝ) * (CB : ℝ) * (r : ℝ) ^ (3 * A) * (L₀ : ℝ) := by
      push_cast
      have h1 := mul_le_mul (show (r : ℝ) + (l : ℝ) ≤ 2 * (r : ℝ) by linarith only [hlr']) hLi
        (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (r : ℝ) by linarith only [hrr])
        (show (0 : ℝ) ≤ (CB : ℝ) * (r : ℝ) ^ (3 * A) * (L₀ : ℝ) by positivity)
      linarith only [h1, h2, hC1]
    have hL1_le : (layerSz r l L₀ (i.val + 1) : ℝ) + 1 ≤
        3 * (CB : ℝ) * (r : ℝ) ^ (3 * A) * (L₀ : ℝ) := by linarith only [hLi1, hC1]
    have hlogM : Real.log ((((r + l) * layerSz r l L₀ i.val : ℕ) : ℝ) + 1) ≤
        Real.log (3 * (r : ℝ) * (CB : ℝ) * (r : ℝ) ^ (3 * A)) + Real.log (L₀ : ℝ) := by
      rw [← Real.log_mul (by positivity) hL₀_pos.ne']
      exact Real.log_le_log (by positivity) hM_le
    have hlogL : Real.log ((layerSz r l L₀ (i.val + 1) : ℝ) + 1) ≤
        Real.log (3 * (CB : ℝ) * (r : ℝ) ^ (3 * A)) + Real.log (L₀ : ℝ) := by
      rw [← Real.log_mul (by positivity) hL₀_pos.ne']
      exact Real.log_le_log (by positivity) hL1_le
    have hlog_add : Real.log (3 * (r : ℝ) * (CB : ℝ) * (r : ℝ) ^ (3 * A)) +
        Real.log (3 * (CB : ℝ) * (r : ℝ) ^ (3 * A)) ≤
        9 * (CB : ℝ) ^ 2 * (r : ℝ) ^ (6 * A + 1) := by
      have ha := (Real.log_le_sub_one_of_pos (show 0 < 3 * (r : ℝ) * (CB : ℝ) * (r : ℝ) ^ (3 * A) by positivity)).trans (sub_le_self _ zero_le_one)
      have hb := (Real.log_le_sub_one_of_pos (show 0 < 3 * (CB : ℝ) * (r : ℝ) ^ (3 * A) by positivity)).trans (sub_le_self _ zero_le_one)
      have hC_sq : (CB : ℝ) ≤ (CB : ℝ) ^ 2 := le_self_pow₀ hCB1r two_ne_zero
      have hr_p : (r : ℝ) * (r : ℝ) ^ (3 * A) ≤ (r : ℝ) ^ (6 * A + 1) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith only [hrr]) (by omega)
      have hr_p2 : (r : ℝ) ^ (3 * A) ≤ (r : ℝ) ^ (6 * A + 1) :=
        pow_le_pow_right₀ (by linarith only [hrr]) (by omega)
      have hm1 := mul_le_mul (show 3 * (CB : ℝ) ≤ 3 * (CB : ℝ) ^ 2 by linarith only [hC_sq]) hr_p (by positivity) (by positivity)
      have hm2 := mul_le_mul (show 3 * (CB : ℝ) ≤ 3 * (CB : ℝ) ^ 2 by linarith only [hC_sq]) hr_p2 (by positivity) (by positivity)
      have hnn : (0 : ℝ) ≤ (CB : ℝ) ^ 2 * (r : ℝ) ^ (6 * A + 1) := by positivity
      linarith only [ha, hb, hm1, hm2, hnn]
    have hlogL₀ : Real.log (L₀ : ℝ) ≤ (K₀ : ℝ) ^ 2 * (g : ℝ) * (r : ℝ) := by
      dsimp only [L₀]; push_cast; rw [Real.log_pow]; push_cast
      have h1 : Real.log ((K₀ : ℝ) * (r : ℝ)) ≤ (K₀ : ℝ) * (r : ℝ) :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (K₀ : ℝ) * (g : ℝ) by positivity)
      linarith only [h2, show (K₀ : ℝ) * (g : ℝ) * ((K₀ : ℝ) * (r : ℝ)) = (K₀ : ℝ) ^ 2 * (g : ℝ) * (r : ℝ) by ring]
    have hsum_nn : 0 ≤ Real.log ((((r + l) * layerSz r l L₀ i.val : ℕ) : ℝ) + 1) +
        Real.log ((layerSz r l L₀ (i.val + 1) : ℝ) + 1) :=
      add_nonneg (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) ((r + l) * layerSz r l L₀ i.val)]))
        (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (layerSz r l L₀ (i.val + 1))]))
    have hm := mul_le_mul_of_nonneg_right (pow_le_one₀ hθ0 hθ1 (n := i.val)) hsum_nn
    linarith only [hm, hlogM, hlogL, hlog_add, hlogL₀]
  have hsum_le : ∑ i : Fin d, θ ^ i.val *
      (Real.log ((((r + l) * layerSz r l L₀ i.val : ℕ) : ℝ) + 1) +
        Real.log ((layerSz r l L₀ (i.val + 1) : ℝ) + 1)) ≤
      ((Cd * r ^ 2 : ℕ) : ℝ) * ((9 * CB ^ 2 * r ^ (6 * A + 1) + 2 * K₀ ^ 2 * g * r : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin d, (9 * (CB : ℝ) ^ 2 * (r : ℝ) ^ (6 * A + 1) +
            2 * (K₀ : ℝ) ^ 2 * (g : ℝ) * (r : ℝ)) := Finset.sum_le_sum fun i _ => hterm i
      _ = (d : ℝ) * (9 * (CB : ℝ) ^ 2 * (r : ℝ) ^ (6 * A + 1) +
            2 * (K₀ : ℝ) ^ 2 * (g : ℝ) * (r : ℝ)) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((Cd * r ^ 2 : ℕ) : ℝ) * (9 * (CB : ℝ) ^ 2 * (r : ℝ) ^ (6 * A + 1) +
            2 * (K₀ : ℝ) ^ 2 * (g : ℝ) * (r : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le) (by positivity)
      _ = _ := by push_cast; ring
  have hK₀r_1 : 1 ≤ K₀ * r := by nlinarith only [hK₀_100, hr]
  have hK₀_ge_Cd : 100 * Cd ≤ K₀ := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hK₀_C
  have hg2 : g ^ 2 ≤ (K₀ * r) ^ g := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 4 ^ g := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (K₀ * r) ^ g := Nat.pow_le_pow_left (by nlinarith only [hK₀_100, hr]) g
  have hnat : 4 + (Cd * r ^ 2) * (9 * CB ^ 2 * r ^ (6 * A + 1) + 2 * K₀ ^ 2 * g * r) ≤ L₀ := by
    have ha : 2 * (4 + Cd * (9 * CB ^ 2) * r ^ (6 * A + 3)) ≤ L₀ := by
      have h1 : 2 * (4 + Cd * (9 * CB ^ 2)) ≤ K₀ ^ (6 * A + 4) := by
        have hsmall : 2 * (4 + Cd * (9 * CB ^ 2)) ≤ K₀ := by
          have : Cd * (9 * CB ^ 2) ≤ 100 * Cd * (9 * CB ^ 2 + 1) := by
            exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_succ _)
          nlinarith only [hK₀_100, hK₀_C, this]
        exact hsmall.trans ((pow_one K₀).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : r ^ (6 * A + 3) ≤ r ^ (6 * A + 4) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : 1 ≤ r ^ (6 * A + 3) := Nat.one_le_pow _ _ (by omega)
      have h4 : 2 * (4 + Cd * (9 * CB ^ 2) * r ^ (6 * A + 3)) ≤
          2 * (4 + Cd * (9 * CB ^ 2)) * r ^ (6 * A + 3) := by nlinarith only [h3]
      calc _ ≤ K₀ ^ (6 * A + 4) * r ^ (6 * A + 4) := h4.trans (Nat.mul_le_mul h1 h2)
        _ = (K₀ * r) ^ (6 * A + 4) := (mul_pow _ _ _).symm
        _ ≤ L₀ := Nat.pow_le_pow_right hK₀r_1 (by nlinarith only [hK₀_A, hg])
    have hb : 2 * (2 * Cd * K₀ ^ 2 * g * r ^ 3) ≤ L₀ := by
      have h1 : 4 * Cd * K₀ ^ 2 ≤ K₀ ^ 3 := by
        rw [show K₀ ^ 3 = K₀ * K₀ ^ 2 by ring]; exact Nat.mul_le_mul_right _ (by omega)
      have h2 : g ≤ g ^ 2 := Nat.le_self_pow two_ne_zero g
      calc 2 * (2 * Cd * K₀ ^ 2 * g * r ^ 3) = (4 * Cd * K₀ ^ 2) * r ^ 3 * g := by ring
        _ ≤ (K₀ ^ 3 * r ^ 3) * g ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
        _ ≤ (K₀ * r) ^ 3 * (K₀ * r) ^ g := by rw [← mul_pow]; exact Nat.mul_le_mul_left _ hg2
        _ = (K₀ * r) ^ (3 + g) := (pow_add _ _ _).symm
        _ ≤ L₀ := Nat.pow_le_pow_right hK₀r_1 (by nlinarith only [hK₀_100, hg])
    have hexp : (Cd * r ^ 2) * (9 * CB ^ 2 * r ^ (6 * A + 1) + 2 * K₀ ^ 2 * g * r) =
        Cd * (9 * CB ^ 2) * r ^ (6 * A + 3) + 2 * Cd * K₀ ^ 2 * g * r ^ 3 := by
      have hrp : r ^ 2 * r ^ (6 * A + 1) = r ^ (6 * A + 3) := by rw [← pow_add]; congr 1; omega
      calc _ = Cd * (9 * CB ^ 2) * (r ^ 2 * r ^ (6 * A + 1)) + 2 * Cd * K₀ ^ 2 * g * r ^ 3 := by ring
        _ = _ := by rw [hrp]
    omega
  have hlog4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hnat_r : (4 : ℝ) + ((Cd * r ^ 2 : ℕ) : ℝ) *
      ((9 * CB ^ 2 * r ^ (6 * A + 1) + 2 * K₀ ^ 2 * g * r : ℕ) : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hnat
  linarith only [hlog4, hsum_le, hnat_r]

/-- Helper: total vertex count across all `d + 1` layers is bounded by `(K * r) ^ (K * g)`. -/
private lemma balanced_total_sz_le {A CB Cd K₀ K r g l d : ℕ}
    (hK₀_100 : 100 ≤ K₀) (hK₀_C : 100 * Cd * (9 * CB ^ 2 + 1) ≤ K₀)
    (hK_ge : K₀ + 3 * A + 3 ≤ K) (hCd1 : 1 ≤ Cd) (hr : 2 ≤ r) (hg : 3 ≤ g)
    (hBd_le : (((r : ℝ) + (l : ℝ)) / (r : ℝ)) ^ d ≤ (CB : ℝ) * (r : ℝ) ^ (3 * A))
    (hd_le : d ≤ Cd * r ^ 2) :
    let L₀ : ℕ := (K₀ * r) ^ (K₀ * g)
    ∑ i : Fin (d + 1), layerSz r l L₀ i.val ≤ (K * r) ^ (K * g) := by
  intro L₀
  have hrr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hB1 : 1 ≤ ((r : ℝ) + (l : ℝ)) / (r : ℝ) := by
    rw [one_le_div hrr0]; linarith only [Nat.cast_nonneg (α := ℝ) l]
  have h1 : ∑ i : Fin (d + 1), layerSz r l L₀ i.val ≤ (d + 1) * CB * r ^ (3 * A) * L₀ := by
    have hsr : ((∑ i : Fin (d + 1), layerSz r l L₀ i.val : ℕ) : ℝ) ≤
        ((d + 1 : ℕ) : ℝ) * ((CB : ℝ) * (r : ℝ) ^ (3 * A) * (L₀ : ℝ)) := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ _i : Fin (d + 1), ((CB : ℝ) * (r : ℝ) ^ (3 * A) * (L₀ : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => (layerSz_le_B_pow (by omega) L₀ i.val).trans ?_
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (Nat.lt_succ_iff.mp i.isLt)) (by positivity)).trans
            (mul_le_mul_of_nonneg_right hBd_le (by positivity))
        _ = _ := by simp
    have h1' : ∑ i : Fin (d + 1), layerSz r l L₀ i.val ≤ (d + 1) * (CB * r ^ (3 * A) * L₀) := by
      exact_mod_cast hsr
    simpa only [mul_assoc] using h1'
  have hd2 : d + 1 ≤ 2 * Cd * r ^ 2 := by
    have : 1 ≤ Cd * r ^ 2 := by nlinarith only [hCd1, hr]
    linarith only [hd_le, this]
  have hpre : (d + 1) * CB * r ^ (3 * A) ≤ (K₀ * r) ^ (3 * A + 3) := by
    rw [mul_pow]
    have hca : 2 * Cd * CB ≤ K₀ := by
      have hsq : CB ≤ 9 * CB ^ 2 + 1 := by have := Nat.le_self_pow two_ne_zero CB; omega
      exact (Nat.mul_le_mul (Nat.mul_le_mul_right Cd (by omega)) hsq).trans hK₀_C
    have hc : 2 * Cd * CB ≤ K₀ ^ (3 * A + 3) :=
      hca.trans ((pow_one K₀).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hrp : r ^ 2 * r ^ (3 * A) ≤ r ^ (3 * A + 3) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (d + 1) * CB * r ^ (3 * A) ≤ (2 * Cd * r ^ 2) * CB * r ^ (3 * A) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd2)
      _ = (2 * Cd * CB) * (r ^ 2 * r ^ (3 * A)) := by ring
      _ ≤ K₀ ^ (3 * A + 3) * r ^ (3 * A + 3) := Nat.mul_le_mul hc hrp
  calc
    ∑ i : Fin (d + 1), layerSz r l L₀ i.val ≤ (K₀ * r) ^ (3 * A + 3) * L₀ :=
      h1.trans (Nat.mul_le_mul_right L₀ hpre)
    _ = (K₀ * r) ^ (3 * A + 3 + K₀ * g) := by rw [← pow_add]
    _ ≤ (K * r) ^ (3 * A + 3 + K₀ * g) := Nat.pow_le_pow_left (by nlinarith only [hK_ge, hr]) _
    _ ≤ (K * r) ^ (K * g) := Nat.pow_le_pow_right (by nlinarith only [hK₀_100, hK_ge, hr])
        (by nlinarith only [hK_ge, hg])

/-- Depth and size budget (`K₀`, `K`, `d`, `L₀`) for fixed `τ, δ`. -/
private lemma exists_balanced_budget {τ δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10 ^ 6) :
    ∃ (K₀ K : ℕ), 10 ≤ K₀ ∧ 1 ≤ K ∧ ∀ (r g l : ℕ), 2 ≤ r → 3 ≤ g → 1 ≤ l → l ≤ r →
      let ξ : ℝ := (l : ℝ) / ((r : ℝ) + (l : ℝ))
      let B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
      let θ : ℝ := (1 + τ * ξ) / B
      let lam : ℝ := δ * ξ / (r : ℝ) ^ 2
      let L₀ : ℕ := (K₀ * r) ^ (K₀ * g)
      ∃ d : ℕ, 1 ≤ d ∧
        100 / lam ≤ (1 + τ * ξ / 2) ^ d ∧
        2 ≤ τ * ξ * (L₀ : ℝ) ∧
        2 * g ≤ L₀ ∧
        8 * r ^ 3 + 1 < (r + l) * L₀ ∧
        8 * (4 * r) ^ (g + 1) < L₀ ∧
        40 * g * ((d + 1) * g * (8 * r) ^ g) < L₀ ∧
        Real.log 4 + ∑ i : Fin d, θ ^ i.val *
            (Real.log ((((r + l) * layerSz r l L₀ i.val : ℕ) : ℝ) + 1) +
              Real.log ((layerSz r l L₀ (i.val + 1) : ℝ) + 1)) ≤ (L₀ : ℝ) ∧
        ∑ i : Fin (d + 1), layerSz r l L₀ i.val ≤ (K * r) ^ (K * g) := by
  let A : ℕ := Nat.ceil (8 / τ) + 1
  let CB : ℕ := Nat.ceil (2 * (200 / δ) ^ A) + 1
  let Cd : ℕ := Nat.ceil (8 / τ * (200 / δ + 3)) + 2
  have hA_ge : 8 / τ ≤ (A : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hCB_ge : 2 * (200 / δ) ^ A ≤ (CB : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hCd_ge : 8 / τ * (200 / δ + 3) + 1 ≤ (Cd : ℝ) := by
    have h1 := Nat.le_ceil (8 / τ * (200 / δ + 3))
    have h2 : (Nat.ceil (8 / τ * (200 / δ + 3)) : ℝ) + 2 = (Cd : ℝ) := by dsimp only [Cd]; push_cast; ring
    linarith only [h1, h2]
  have hCB1 : 1 ≤ CB := Nat.succ_pos _
  have hCd1 : 1 ≤ Cd := by omega
  let K₀ : ℕ := max 100 (max (3 * A + 10) (max (100 * Cd * (9 * CB ^ 2 + 1)) (Nat.ceil (4 / τ))))
  let K : ℕ := K₀ + 3 * A + 10
  have hK₀_100 : 100 ≤ K₀ := le_max_left _ _
  have hK₀_A : 3 * A + 10 ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hK₀_C : 100 * Cd * (9 * CB ^ 2 + 1) ≤ K₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK₀_τ : Nat.ceil (4 / τ) ≤ K₀ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K₀, K, by omega, by omega, fun r g l hr hg hl1 hlr => ?_⟩
  intro ξ B θ lam L₀
  obtain ⟨d, hd_pos, hd_spec, hBd_le, hd_le⟩ :=
    balanced_depth_bounds hτ0 hτ1 hδ0 hδ1 hA_ge hCB_ge hCd_ge hr hl1 hlr
  have hrr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlr' : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
  have hl1' : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have hrl0 : (0 : ℝ) < (r : ℝ) + (l : ℝ) := by linarith only [hrr0, hl1']
  have hξ_lo : 1 / (2 * (r : ℝ)) ≤ ξ := by
    dsimp only [ξ]; rw [div_le_div_iff₀ (by positivity) hrl0]
    have hm := le_mul_of_one_le_left hrr0.le hl1'
    linarith only [hm, hlr']
  have hξ0 : 0 ≤ ξ := by dsimp only [ξ]; positivity
  have hθ0 : 0 ≤ θ := by dsimp only [θ, B]; positivity
  have hθ1 : θ ≤ 1 := by
    have hdiff : 1 - θ = (1 - τ) * ξ + τ * ξ ^ 2 := by
      dsimp only [θ, B, ξ]; field_simp [hrr0.ne', hrl0.ne']; ring
    have h1 := mul_nonneg (show 0 ≤ 1 - τ by linarith only [hτ1]) hξ0
    have h2 := mul_nonneg hτ0.le (sq_nonneg ξ)
    linarith only [hdiff, h1, h2]
  have hK₀r_1 : 1 ≤ K₀ * r := by nlinarith only [hK₀_100, hr]
  have hK₀_ge_Cd : 100 * Cd ≤ K₀ := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hK₀_C
  have hg2 : g ^ 2 ≤ (K₀ * r) ^ g := by
    calc g ^ 2 ≤ (2 ^ g) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2
      _ = 4 ^ g := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (K₀ * r) ^ g := Nat.pow_le_pow_left (by nlinarith only [hK₀_100, hr]) g
  have hL₀_pow : ∀ a b : ℕ, a + b ≤ K₀ → (K₀ * r) ^ a * (K₀ * r) ^ (b * g) ≤ L₀ := by
    intro a b hab; rw [← pow_add]; exact Nat.pow_le_pow_right hK₀r_1 (by nlinarith only [hab, hg])
  refine ⟨d, hd_pos, hd_spec, ?_, ?_, ?_, ?_, ?_,
    balanced_log_sum_le hCB1 hK₀_100 hK₀_A hK₀_C hr hg hlr hθ0 hθ1 hBd_le hd_le,
    balanced_total_sz_le hK₀_100 hK₀_C (by omega) hCd1 hr hg hBd_le hd_le⟩
  · have h1 : 4 / τ ≤ (K₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hK₀_τ)
    have h2 : K₀ * r ≤ L₀ := by
      simpa only [pow_one] using Nat.pow_le_pow_right hK₀r_1 (by nlinarith only [hK₀_100, hg] : 1 ≤ K₀ * g)
    have h3 : (4 / τ) * (r : ℝ) ≤ (L₀ : ℝ) :=
      (mul_le_mul_of_nonneg_right h1 hrr0.le).trans (by exact_mod_cast h2)
    have h4 : τ * (1 / (2 * (r : ℝ))) * ((4 / τ) * (r : ℝ)) = 2 := by field_simp [hτ0.ne', hrr0.ne']; norm_num
    have h5 := mul_le_mul (mul_le_mul_of_nonneg_left hξ_lo hτ0.le) h3 (by positivity) (by positivity)
    linarith only [h4, h5]
  · calc 2 * g ≤ g ^ 2 := by nlinarith only [hg]
      _ ≤ (K₀ * r) ^ g := hg2
      _ ≤ L₀ := Nat.pow_le_pow_right hK₀r_1 (Nat.le_mul_of_pos_left g (by omega))
  · have h1 : (K₀ * r) ^ 3 ≤ L₀ := Nat.pow_le_pow_right hK₀r_1 (by nlinarith only [hK₀_100, hg])
    have h2 : 8 * r ^ 3 + 1 < (K₀ * r) ^ 3 := by
      rw [mul_pow]; have : 100 ^ 3 ≤ K₀ ^ 3 := Nat.pow_le_pow_left hK₀_100 3
      have : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ (by omega); nlinarith only [this, ‹100 ^ 3 ≤ K₀ ^ 3›]
    exact lt_of_lt_of_le (h2.trans_le h1) (Nat.le_mul_of_pos_left L₀ (by omega))
  · calc 8 * (4 * r) ^ (g + 1) = 32 * r * (4 * r) ^ g := by rw [pow_succ']; ring
      _ < (K₀ * r) ^ 1 * (4 * r) ^ g := by
        rw [pow_one]; exact Nat.mul_lt_mul_of_pos_right (by nlinarith only [hK₀_100, hr]) (by positivity)
      _ ≤ (K₀ * r) ^ 1 * (K₀ * r) ^ (1 * g) := by
        rw [one_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith only [hK₀_100, hr]) g)
      _ ≤ L₀ := hL₀_pow 1 1 (by omega)
  · have hd2 : d + 1 ≤ 2 * Cd * r ^ 2 := by
      have : 1 ≤ Cd * r ^ 2 := by nlinarith only [hCd1, hr]
      linarith only [hd_le, this]
    have h1 : 80 * Cd * r ^ 2 < (K₀ * r) ^ 2 := by
      rw [mul_pow]
      exact Nat.mul_lt_mul_of_pos_right (by nlinarith only [hK₀_100, hK₀_ge_Cd]) (by nlinarith only [hr])
    have h40 : 40 * (d + 1) ≤ 80 * Cd * r ^ 2 := by linarith only [hd2]
    calc 40 * g * ((d + 1) * g * (8 * r) ^ g) = (40 * (d + 1)) * g ^ 2 * (8 * r) ^ g := by ring
      _ ≤ (80 * Cd * r ^ 2) * g ^ 2 * (8 * r) ^ g :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h40)
      _ < (K₀ * r) ^ 2 * g ^ 2 * (8 * r) ^ g :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h1 (by positivity)) (by positivity)
      _ ≤ (K₀ * r) ^ 2 * (K₀ * r) ^ g * (K₀ * r) ^ g :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hg2) (Nat.pow_le_pow_left (by nlinarith only [hK₀_100, hr]) g)
      _ = (K₀ * r) ^ 2 * (K₀ * r) ^ (2 * g) := by rw [two_mul, pow_add, mul_assoc]
      _ ≤ L₀ := hL₀_pow 2 2 (by omega)

/-! #### Slot multigraphs and short-cycle counting -/

private abbrev SlotVert {d : ℕ} (sz : Fin (d + 1) → ℕ) :=
  Σ i : Fin (d + 1), Fin (sz i)

private abbrev SlotEdge (r : ℕ) {d : ℕ} (sz : Fin (d + 1) → ℕ) :=
  Σ i : Fin d, Fin (sz i.succ) × Fin r

private abbrev SlotAssign (r : ℕ) {d : ℕ} (sz : Fin (d + 1) → ℕ) :=
  (i : Fin d) → Fin (sz i.succ) → Fin r → Fin (sz i.castSucc)

private def cfgToAssign {r l d : ℕ} (hrl : 1 ≤ r + l) (sz : Fin (d + 1) → ℕ)
    (hsz : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc)
    (π : SlotCfg r l d sz) : SlotAssign r sz :=
  fun i j t => slotParent r l (sz i.castSucc) (sz i.succ) (hsz i) hrl (π i) j t

private def edgePar {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (e : SlotEdge r sz) : SlotVert sz :=
  ⟨e.1.castSucc, par e.1 e.2.1 e.2.2⟩

private def edgeCh {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (e : SlotEdge r sz) : SlotVert sz :=
  ⟨e.1.succ, e.2.1⟩

private def slotJoins {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (e : SlotEdge r sz) (u v : SlotVert sz) : Prop :=
  (edgePar par e = u ∧ edgeCh e = v) ∨ (edgePar par e = v ∧ edgeCh e = u)

private lemma slotJoins_symm {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    {par : SlotAssign r sz} {e : SlotEdge r sz} {u v : SlotVert sz}
    (h : slotJoins par e u v) : slotJoins par e v u :=
  h.symm

private lemma slotJoins_ne {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    {par : SlotAssign r sz} {e : SlotEdge r sz} {u v : SlotVert sz}
    (h : slotJoins par e u v) : u ≠ v := by
  rintro rfl
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := congrArg (fun x : SlotVert sz => x.1.val) (h1.trans h2.symm); simp [edgePar, edgeCh] at this
  · have := congrArg (fun x : SlotVert sz => x.1.val) (h1.trans h2.symm); simp [edgePar, edgeCh] at this

private def upDeg {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (i : Fin d) (u : Fin (sz i.castSucc)) : ℕ :=
  (Finset.univ.filter fun p : Fin (sz i.succ) × Fin r => par i p.1 p.2 = u).card

/-- Directed rooted slot-cycle of length `s` (`s ≥ 2`). -/
private def IsSlotCycle {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (s : ℕ) (ve : Fin s → SlotVert sz × SlotEdge r sz) : Prop :=
  Function.Injective (fun k => (ve k).1) ∧
  Function.Injective (fun k => (ve k).2) ∧
  ∀ k : Fin s, slotJoins par (ve k).2 (ve k).1 (ve ⟨(k.val + 1) % s, Nat.mod_lt _ (by have := k.isLt; omega)⟩).1

private def shortCycleCount {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (g : ℕ) : ℕ :=
  open Classical in
  ∑ s : Fin g, if 2 ≤ s.val then (Finset.univ.filter (IsSlotCycle par s.val)).card else 0

/-- Underlying simple graph of a slot assignment. -/
private def slotSimple {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) : SimpleGraph (SlotVert sz) where
  Adj u v := ∃ e : SlotEdge r sz, slotJoins par e u v
  symm := ⟨fun _ _ ⟨e, h⟩ => ⟨e, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h⟩ => slotJoins_ne h rfl⟩

/-- No parallel edges: every child's `r` parent slots point to distinct parents. -/
private def NoParallel {r d : ℕ} {sz : Fin (d + 1) → ℕ} (par : SlotAssign r sz) : Prop :=
  ∀ (i : Fin d) (j : Fin (sz i.succ)), Function.Injective (par i j)

/-- Swapping two parent assignments in layer pair `i`. -/
private def switchAssign {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (i : Fin d) (e₁ e₂ : Fin (sz i.succ) × Fin r) : SlotAssign r sz :=
  fun i' j t =>
    if hi : i' = i then
      let p := Equiv.swap e₁ e₂ (⟨j.val, by rw [← hi]; exact j.isLt⟩, t)
      ⟨(par i p.1 p.2).val, by rw [hi]; exact (par i p.1 p.2).isLt⟩
    else par i' j t

private lemma upDeg_switch {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (i : Fin d) (e₁ e₂ : Fin (sz i.succ) × Fin r)
    (i' : Fin d) (u : Fin (sz i'.castSucc)) :
    upDeg (switchAssign par i e₁ e₂) i' u = upDeg par i' u := by
  by_cases hi : i' = i
  · subst hi; dsimp [upDeg, switchAssign]
    apply Finset.card_bij (fun p _ => Equiv.swap e₁ e₂ p)
    · intro p hp; simpa using hp
    · intro _ _ _ _ h; exact (Equiv.swap e₁ e₂).injective h
    · intro p hp; exact ⟨Equiv.swap e₁ e₂ p, by simpa using hp, Equiv.swap_apply_self _ _ p⟩
  · simp [upDeg, switchAssign, hi]

private lemma switchAssign_eq_of_ne {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (i : Fin d) (e₁ e₂ : Fin (sz i.succ) × Fin r)
    (e : SlotEdge r sz) (h1 : e ≠ ⟨i, e₁⟩) (h2 : e ≠ ⟨i, e₂⟩) :
    edgePar (switchAssign par i e₁ e₂) e = edgePar par e := by
  obtain ⟨i', j, t⟩ := e
  by_cases hi : i' = i
  · subst hi
    have hn1 : (j, t) ≠ e₁ := fun h => h1 (by rw [h])
    have hn2 : (j, t) ≠ e₂ := fun h => h2 (by rw [h])
    simp [edgePar, switchAssign, Equiv.swap_apply_of_ne_of_ne hn1 hn2]
  · simp [edgePar, switchAssign, hi]

private lemma switchAssign_e1 {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (i : Fin d) (e₁ e₂ : Fin (sz i.succ) × Fin r) :
    edgePar (switchAssign par i e₁ e₂) ⟨i, e₁⟩ = edgePar par ⟨i, e₂⟩ := by
  simp [edgePar, switchAssign]

private lemma switchAssign_e2 {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (i : Fin d) (e₁ e₂ : Fin (sz i.succ) × Fin r) :
    edgePar (switchAssign par i e₁ e₂) ⟨i, e₂⟩ = edgePar par ⟨i, e₁⟩ := by
  simp [edgePar, switchAssign]

private def diffEdges {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par₀ par : SlotAssign r sz) : Finset (SlotEdge r sz) :=
  Finset.univ.filter fun e => par₀ e.1 e.2.1 e.2.2 ≠ par e.1 e.2.1 e.2.2

private lemma diffEdges_switch_le {r d : ℕ} {sz : Fin (d + 1) → ℕ}
    (par₀ par : SlotAssign r sz) (i : Fin d) (e₁ e₂ : Fin (sz i.succ) × Fin r) :
    (diffEdges par₀ (switchAssign par i e₁ e₂)).card ≤ (diffEdges par₀ par).card + 2 := by
  have hsub : diffEdges par₀ (switchAssign par i e₁ e₂) ⊆
      insert ⟨i, e₁⟩ (insert ⟨i, e₂⟩ (diffEdges par₀ par)) := by
    intro e he
    by_cases h1 : e = ⟨i, e₁⟩
    · simp [h1]
    · by_cases h2 : e = ⟨i, e₂⟩
      · simp [h2]
      · simp only [Finset.mem_insert, h1, h2, false_or, diffEdges, Finset.mem_filter,
          Finset.mem_univ, true_and] at he ⊢
        have heq := switchAssign_eq_of_ne par i e₁ e₂ e h1 h2
        have hp : switchAssign par i e₁ e₂ e.1 e.2.1 e.2.2 = par e.1 e.2.1 e.2.2 := by
          simp only [edgePar, Sigma.mk.inj_iff, true_and] at heq; exact eq_of_heq heq
        rwa [← hp]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))

/-- Permutation bound: fraction sending every `p ∈ S` into a prescribed bucket of size `≤ K`. -/
private lemma perm_bucket_card_le {M L K : ℕ} (f : Fin M → Fin L)
    (hf : ∀ u : Fin L, (Finset.univ.filter fun q : Fin M => f q = u).card ≤ K)
    (S : Finset (Fin M)) (tgt : Fin M → Fin L) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin M) => ∀ p ∈ S, f (π p) = tgt p).card ≤
      K ^ S.card * (M - S.card).factorial := by
  classical
  -- Count injective restricted maps `g : {p // p ∈ S} → Fin M` satisfying `f (g p) = tgt p`.
  let InjMaps : Finset ({ p // p ∈ S } → Fin M) :=
    Finset.univ.filter fun g => Function.Injective g ∧ ∀ p, f (g p) = tgt p.1
  have hinj_le : ∀ (T : Finset (Fin M)),
      (Finset.univ.filter fun g : { p // p ∈ T } → Fin M =>
        Function.Injective g ∧ ∀ p, f (g p) = tgt p.1).card ≤ K ^ T.card := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      rw [Finset.card_empty, pow_zero]
      exact (Finset.card_le_univ _).trans (by simp)
    | @insert a T ha ih =>
      rw [Finset.card_insert_of_notMem ha, pow_succ']
      let e : ({ p // p ∈ insert a T } → Fin M) ≃ Fin M × ({ p // p ∈ T } → Fin M) :=
        { toFun := fun g => (g ⟨a, Finset.mem_insert_self a T⟩,
            fun p => g ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
          invFun := fun ⟨y, g'⟩ p =>
            if hp : p.1 ∈ T then g' ⟨p.1, hp⟩ else y
          left_inv := fun g => by
            ext ⟨p, hp⟩; by_cases h : p ∈ T
            · simp [h]
            · obtain rfl : p = a := (Finset.mem_insert.mp hp).resolve_right h
              simp [h]
          right_inv := fun ⟨y, g'⟩ => by ext <;> simp [ha] }
      let A := Finset.univ.filter fun q : Fin M => f q = tgt a
      let B := Finset.univ.filter fun g' : { p // p ∈ T } → Fin M =>
        Function.Injective g' ∧ ∀ p, f (g' p) = tgt p.1
      have hcard : (Finset.univ.filter fun g : { p // p ∈ insert a T } → Fin M =>
          Function.Injective g ∧ ∀ p, f (g p) = tgt p.1).card ≤ (A ×ˢ B).card := by
        apply Finset.card_le_card_of_injOn e
        · intro g hg
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          simp only [Finset.mem_coe, Finset.mem_product, A, B, Finset.mem_filter, Finset.mem_univ,
            true_and, e, Equiv.coe_fn_mk]
          exact ⟨hg.2 _, fun p₁ p₂ h => Subtype.ext (congrArg (Subtype.val : { p // p ∈ insert a T } → Fin M) (hg.1 h)), fun p => hg.2 _⟩
        · intro _ _ _ _ h; exact e.injective h
      exact hcard.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul (hf _) ih)
  -- Each `g ∈ InjMaps` has `(M - S.card)!` extensions to `Perm (Fin M)`.
  have hfiber : ∀ g ∈ InjMaps,
      (Finset.univ.filter fun π : Equiv.Perm (Fin M) =>
        (fun p : { p // p ∈ S } => π p.1) = g).card = (M - S.card).factorial := by
    intro g hg
    have hginj : Function.Injective g := (Finset.mem_filter.mp hg).2.1
    let img : Finset (Fin M) := Finset.univ.image g
    have himgc : img.card = S.card := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe]
    have hcompl_card : Fintype.card { p : Fin M // p ∉ S } = Fintype.card { q : Fin M // q ∉ img } := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, himgc]
    let e0 : { p : Fin M // p ∉ S } ≃ { q : Fin M // q ∉ img } := Fintype.equivOfCardEq hcompl_card
    rw [show (M - S.card).factorial = Fintype.card (Equiv.Perm { p : Fin M // p ∉ S }) by
      rw [Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]]
    rw [← Finset.card_univ]
    let extPerm : Equiv.Perm { p : Fin M // p ∉ S } → Equiv.Perm (Fin M) := fun σ =>
      { toFun := fun p => if hp : p ∈ S then g ⟨p, hp⟩ else (e0 (σ ⟨p, hp⟩)).1
        invFun := fun q => if hq : q ∈ img then
            (Classical.choose (Finset.mem_image.mp hq)).1
          else (σ.symm (e0.symm ⟨q, hq⟩)).1
        left_inv := fun p => by
          by_cases hp : p ∈ S
          · have hmem : g ⟨p, hp⟩ ∈ img := Finset.mem_image_of_mem g (Finset.mem_univ _)
            simp only [hp, ↓reduceDIte, hmem]
            exact congrArg Subtype.val (hginj (Classical.choose_spec (Finset.mem_image.mp hmem)).2)
          · have hnm : (e0 (σ ⟨p, hp⟩)).1 ∉ img := (e0 (σ ⟨p, hp⟩)).2
            dsimp only; rw [dite_eq_right_of_eq_false (eq_false hp), dite_eq_right_of_eq_false (eq_false hnm)]
            simp
        right_inv := fun q => by
          by_cases hq : q ∈ img
          · set x := Classical.choose (Finset.mem_image.mp hq)
            have hx2 : x.1 ∈ S := x.2
            dsimp only; rw [dite_eq_left_of_eq_true (eq_true hq), dite_eq_left_of_eq_true (eq_true hx2)]
            exact (Classical.choose_spec (Finset.mem_image.mp hq)).2
          · have hnm : (σ.symm (e0.symm ⟨q, hq⟩)).1 ∉ S := (σ.symm (e0.symm ⟨q, hq⟩)).2
            dsimp only; rw [dite_eq_right_of_eq_false (eq_false hq), dite_eq_right_of_eq_false (eq_false hnm)]
            simp }
    apply Finset.card_bij (fun π hπ => by
      have hres := (Finset.mem_filter.mp hπ).2
      refine ⟨fun p => e0.symm ⟨π p.1, fun hm => p.2 ?_⟩,
        fun p => ⟨π.symm (e0 p).1, fun hm => (e0 p).2 ?_⟩, ?_, ?_⟩
      · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hm
        have hrx := congrFun hres x
        rw [← hrx] at hx; exact (π.injective hx) ▸ x.2
      · rw [show (e0 p).1 = g ⟨π.symm (e0 p).1, hm⟩ by
          have hrx := congrFun hres ⟨π.symm (e0 p).1, hm⟩; simpa using hrx]
        exact Finset.mem_image_of_mem g (Finset.mem_univ _)
      · intro p; simp
      · intro p; simp)
    · intro _ _; exact Finset.mem_univ _
    · intro π₁ h₁ π₂ h₂ heq
      have r₁ := (Finset.mem_filter.mp h₁).2; have r₂ := (Finset.mem_filter.mp h₂).2
      ext p; by_cases hp : p ∈ S
      · exact congrArg Fin.val ((congrFun r₁ ⟨p, hp⟩).trans (congrFun r₂ ⟨p, hp⟩).symm)
      · have := congrArg (fun x => (e0 x).1.val) (Equiv.congr_fun heq ⟨p, hp⟩)
        simpa using this
    · intro σ _
      refine ⟨extPerm σ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; ext p; simp [extPerm, p.2]
      · ext p; simp [extPerm, p.2]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun π p => π p.1) (t := InjMaps) (by
    intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p₁ p₂ h => Subtype.ext (π.injective h), fun p => hπ' p.1 p.2⟩)]
  calc
    ∑ g ∈ InjMaps, _ ≤ ∑ g ∈ InjMaps,
        (Finset.univ.filter fun π : Equiv.Perm (Fin M) =>
          (fun p : { p // p ∈ S } => π p.1) = g).card := by
      apply Finset.sum_le_sum; intro g _; apply Finset.card_le_card; intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢; exact hπ.2
    _ = InjMaps.card * (M - S.card).factorial := by
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    _ ≤ K ^ S.card * (M - S.card).factorial := Nat.mul_le_mul_right _ (hinj_le S)

private lemma perm_bucket_prob_le {M L K : ℕ} (f : Fin M → Fin L)
    (hf : ∀ u : Fin L, (Finset.univ.filter fun q : Fin M => f q = u).card ≤ K)
    (S : Finset (Fin M)) (hSM : 2 * S.card ≤ M) (hML : M = K * L) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (tgt : Fin M → Fin L) :
    ((Finset.univ.filter fun π : Equiv.Perm (Fin M) => ∀ p ∈ S, f (π p) = tgt p).card : ℝ) /
      (M.factorial : ℝ) ≤ (2 / (L : ℝ)) ^ S.card := by
  have hfac_id : ∀ n : ℕ, n ≤ M → (M - n).factorial * ∏ j ∈ Finset.range n, (M - j) = M.factorial := by
    intro n; induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [Finset.prod_range_succ, ← mul_assoc]
      have h1 : (M - (k + 1)).factorial * (M - k) = (M - k).factorial := by
        rw [show M - k = (M - (k + 1)) + 1 by omega, Nat.factorial_succ, mul_comm]
      rw [show (M - (k + 1)).factorial * (∏ j ∈ Finset.range k, (M - j)) * (M - k) =
          (M - (k + 1)).factorial * (M - k) * ∏ j ∈ Finset.range k, (M - j) by ring, h1]
      exact ih (by omega)
  have hdesc : M ^ S.card ≤ 2 ^ S.card * ∏ j ∈ Finset.range S.card, (M - j) := by
    rw [show M ^ S.card = ∏ _j ∈ Finset.range S.card, M by simp,
      show 2 ^ S.card = ∏ _j ∈ Finset.range S.card, 2 by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun j hj => by have := Finset.mem_range.mp hj; omega
  have hnat : (Finset.univ.filter fun π : Equiv.Perm (Fin M) => ∀ p ∈ S, f (π p) = tgt p).card *
      M ^ S.card ≤ (2 * K) ^ S.card * M.factorial := by
    calc
      _ ≤ (K ^ S.card * (M - S.card).factorial) * (2 ^ S.card * ∏ j ∈ Finset.range S.card, (M - j)) :=
        Nat.mul_le_mul (perm_bucket_card_le f hf S tgt) hdesc
      _ = (2 * K) ^ S.card * ((M - S.card).factorial * ∏ j ∈ Finset.range S.card, (M - j)) := by
        rw [mul_pow]; ring
      _ = (2 * K) ^ S.card * M.factorial := by rw [hfac_id S.card (by omega)]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by subst hML; positivity
  have hK_ne : (K : ℝ) ≠ 0 := by positivity
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  have hr : ((Finset.univ.filter fun π : Equiv.Perm (Fin M) => ∀ p ∈ S, f (π p) = tgt p).card : ℝ) *
      (M : ℝ) ^ S.card ≤ (2 * (K : ℝ)) ^ S.card * (M.factorial : ℝ) := by exact_mod_cast hnat
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos M))]
  have hrat : (2 / (L : ℝ)) ^ S.card * (M : ℝ) ^ S.card = (2 * (K : ℝ)) ^ S.card := by
    have hMr : (M : ℝ) = (K : ℝ) * (L : ℝ) := by exact_mod_cast hML
    rw [← mul_pow, hMr]; field_simp [hL_pos.ne']
  rw [← mul_le_mul_iff_left₀ (pow_pos hM_pos S.card)]
  calc
    _ ≤ (2 * (K : ℝ)) ^ S.card * (M.factorial : ℝ) := hr
    _ = (2 / (L : ℝ)) ^ S.card * (M.factorial : ℝ) * (M : ℝ) ^ S.card := by rw [← hrat]; ring

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma div_bucket_card {M L K : ℕ} (hM : M = K * L) (hK : 1 ≤ K) (u : Fin L) :
    (Finset.univ.filter fun q : Fin M =>
      (⟨q.val / K, Nat.div_lt_of_lt_mul (hM ▸ q.isLt)⟩ : Fin L) = u).card = K := by
  subst hM
  refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin K)).card = K)
  symm
  apply Finset.card_bij (fun a _ => ⟨K * u.val + a.val, by
    calc K * u.val + a.val < K * u.val + K := Nat.add_lt_add_left a.isLt _
      _ = K * (u.val + 1) := by ring
      _ ≤ K * L := Nat.mul_le_mul_left K u.isLt⟩)
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      Nat.mul_add_div hK, Nat.div_eq_of_lt a.isLt, add_zero]
  · intro a₁ _ a₂ _ h
    simp only [Fin.mk.injEq] at h
    exact Fin.ext (Nat.add_left_cancel h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff] at hq
    refine ⟨⟨q.val % K, Nat.mod_lt _ hK⟩, Finset.mem_univ _, Fin.ext ?_⟩
    have := Nat.div_add_mod q.val K; rw [hq] at this; exact this

/-- Independent product of `perm_bucket_prob_le` over all layer pairs `i : Fin d`. -/
private lemma cfg_edges_prob_le {r l d : ℕ} (hr : 1 ≤ r) (hrl : 1 ≤ r + l) (sz : Fin (d + 1) → ℕ)
    (hsz_pos : ∀ i, 1 ≤ sz i) (hsz : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc)
    (E : Finset (SlotEdge r sz)) (hE : ∀ i : Fin d, 2 * E.card ≤ sz i.castSucc)
    (tgt : (e : SlotEdge r sz) → Fin (sz e.1.castSucc)) :
    ((Finset.univ.filter fun π : SlotCfg r l d sz =>
        ∀ e ∈ E, cfgToAssign hrl sz hsz π e.1 e.2.1 e.2.2 = tgt e).card : ℝ) /
      (Fintype.card (SlotCfg r l d sz) : ℝ) ≤
    ∏ e ∈ E, (2 / (sz e.1.castSucc : ℝ)) := by
  classical
  let posOf (i : Fin d) (p : Fin (sz i.succ) × Fin r) : Fin ((r + l) * sz i.castSucc) :=
    ⟨r * p.1.val + p.2.val, by
      have : r * p.1.val + p.2.val < r * sz i.succ := by
        calc r * p.1.val + p.2.val < r * p.1.val + r := Nat.add_lt_add_left p.2.isLt _
          _ = r * (p.1.val + 1) := by ring
          _ ≤ r * sz i.succ := Nat.mul_le_mul_left r p.1.isLt
      exact lt_of_lt_of_le this (hsz i)⟩
  have hpos_inj : ∀ i, Function.Injective (posOf i) := by
    intro i ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ heq
    have hv : r * j₁.val + t₁.val = r * j₂.val + t₂.val := congrArg Fin.val heq
    have hj : j₁.val = j₂.val := by
      have h1 := congrArg (· / r) hv
      rw [Nat.mul_add_div hr, Nat.mul_add_div hr,
        Nat.div_eq_of_lt t₁.isLt, Nat.div_eq_of_lt t₂.isLt, add_zero, add_zero] at h1
      exact h1
    rw [hj] at hv
    exact Prod.ext (Fin.ext hj) (Fin.ext (Nat.add_left_cancel hv))
  let Pi (i : Fin d) : Finset (Fin (sz i.succ) × Fin r) :=
    Finset.univ.filter fun p => (⟨i, p⟩ : SlotEdge r sz) ∈ E
  let Si (i : Fin d) : Finset (Fin ((r + l) * sz i.castSucc)) := (Pi i).image (posOf i)
  have hSi_card : ∀ i, (Si i).card = (Pi i).card := fun i =>
    Finset.card_image_of_injective _ (hpos_inj i)
  have hPi_le : ∀ i, (Pi i).card ≤ E.card := fun i => by
    apply Finset.card_le_card_of_injOn (fun p => (⟨i, p⟩ : SlotEdge r sz))
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro _ _ _ _ h; simp only [Sigma.mk.inj_iff, true_and] at h; exact eq_of_heq h
  let fbucket (i : Fin d) (q : Fin ((r + l) * sz i.castSucc)) : Fin (sz i.castSucc) :=
    ⟨q.val / (r + l), Nat.div_lt_of_lt_mul q.isLt⟩
  let tgti (i : Fin d) (q : Fin ((r + l) * sz i.castSucc)) : Fin (sz i.castSucc) :=
    if hq : q ∈ Si i then tgt ⟨i, Classical.choose (Finset.mem_image.mp hq)⟩ else ⟨0, hsz_pos _⟩
  let Good (i : Fin d) : Finset (Equiv.Perm (Fin ((r + l) * sz i.castSucc))) :=
    Finset.univ.filter fun σ => ∀ q ∈ Si i, fbucket i (σ q) = tgti i q
  have hsub : (Finset.univ.filter fun π : SlotCfg r l d sz =>
        ∀ e ∈ E, cfgToAssign hrl sz hsz π e.1 e.2.1 e.2.2 = tgt e) ⊆
      Fintype.piFinset Good := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    rw [Fintype.mem_piFinset]; intro i
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    intro q hq
    set p := Classical.choose (Finset.mem_image.mp hq)
    obtain ⟨hp_mem, hp_eq⟩ := Classical.choose_spec (Finset.mem_image.mp hq)
    simp only [tgti, hq, ↓reduceDIte]
    have h1 : fbucket i ((π i) (posOf i p)) = tgt ⟨i, p⟩ :=
      hπ ⟨i, p⟩ (Finset.mem_filter.mp hp_mem).2
    exact (congrArg (fun z => fbucket i ((π i) z)) hp_eq.symm).trans h1
  have hcard_le : ((Finset.univ.filter fun π : SlotCfg r l d sz =>
        ∀ e ∈ E, cfgToAssign hrl sz hsz π e.1 e.2.1 e.2.2 = tgt e).card : ℝ) ≤
      ∏ i : Fin d, ((Good i).card : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Fintype.card_piFinset Good)
  have htot_card : (Fintype.card (SlotCfg r l d sz) : ℝ) =
      ∏ i : Fin d, (((r + l) * sz i.castSucc).factorial : ℝ) := by
    rw [← Nat.cast_prod]; congr 1
    simp [SlotCfg, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin]
  have hE_prod : ∏ e ∈ E, (2 / (sz e.1.castSucc : ℝ)) =
      ∏ i : Fin d, (2 / (sz i.castSucc : ℝ)) ^ (Si i).card := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := E) (t := (Finset.univ : Finset (Fin d)))
      (g := Sigma.fst) (fun _ _ => Finset.mem_univ _)]
    apply Finset.prod_congr rfl; intro i _
    rw [Finset.prod_congr rfl (fun e he => by
      have hi : e.1 = i := (Finset.mem_filter.mp he).2; rw [hi]),
      Finset.prod_const, hSi_card i]
    congr 1
    apply Finset.card_bij (fun e he => cast (by rw [(Finset.mem_filter.mp he).2]) e.2)
    · intro e he
      obtain ⟨heE, rfl⟩ := Finset.mem_filter.mp he
      simpa [Pi] using heE
    · intro e₁ h₁ e₂ h₂ heq
      obtain ⟨_, rfl⟩ := Finset.mem_filter.mp h₁
      obtain ⟨_, h2i⟩ := Finset.mem_filter.mp h₂
      obtain ⟨i₁, p₁⟩ := e₁; obtain ⟨i₂, p₂⟩ := e₂; dsimp only at h2i heq; subst h2i
      simp only [cast_eq] at heq; rw [heq]
    · intro p hp
      exact ⟨⟨i, p⟩, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, rfl⟩, rfl⟩
  rw [htot_card, hE_prod]
  calc
    _ ≤ (∏ i : Fin d, ((Good i).card : ℝ)) /
          ∏ i : Fin d, (((r + l) * sz i.castSucc).factorial : ℝ) :=
      div_le_div_of_nonneg_right hcard_le (Finset.prod_nonneg fun i _ => by positivity)
    _ = ∏ i : Fin d, ((Good i).card : ℝ) / (((r + l) * sz i.castSucc).factorial : ℝ) := by
      rw [Finset.prod_div_distrib]
    _ ≤ ∏ i : Fin d, (2 / (sz i.castSucc : ℝ)) ^ (Si i).card := by
      apply prod_le_prod_nonneg _ (fun i _ => by positivity)
      intro i _
      apply perm_bucket_prob_le (fbucket i) (fun u => (div_bucket_card rfl hrl u).le) (Si i)
      · rw [hSi_card i]
        calc 2 * (Pi i).card ≤ 2 * E.card := Nat.mul_le_mul_left 2 (hPi_le i)
          _ ≤ sz i.castSucc := hE i
          _ ≤ (r + l) * sz i.castSucc := Nat.le_mul_of_pos_left _ hrl
      · rfl
      · exact hrl
      · exact hsz_pos _

/-- Unused-slot collision probability in pair 0 is `< 1 / 4`. -/
private lemma unused_collision_prob_lt {r l L₀ L₁ : ℕ} (hrl : 1 ≤ r + l)
    (hL₁_gt : (r + l) * L₀ < r * L₁ + r) (_hL₀ : 1 ≤ L₀)
    (hbig : 8 * r ^ 3 + 1 < (r + l) * L₀) (hlr : l ≤ r) :
    let M := (r + l) * L₀
    let bad := Finset.univ.filter fun π : Equiv.Perm (Fin M) =>
      ∃ p₁ p₂ : Fin M, r * L₁ ≤ p₁.val ∧ r * L₁ ≤ p₂.val ∧ p₁ ≠ p₂ ∧
        (π p₁).val / (r + l) = (π p₂).val / (r + l)
    4 * bad.card < M.factorial := by
  classical
  intro M bad
  let U : Finset (Fin M) := Finset.univ.filter fun p => r * L₁ ≤ p.val
  have hUc : U.card ≤ r := by
    have hsub : U ⊆ (Finset.Ico (r * L₁) M).attach.image
        (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
      intro p hp; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_image]
      exact ⟨⟨p.val, Finset.mem_Ico.mpr ⟨hp, p.isLt⟩⟩, Finset.mem_attach _ _, rfl⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
      (by simp [Nat.card_Ico]; omega)
  let fb (q : Fin M) : Fin L₀ := ⟨q.val / (r + l), Nat.div_lt_of_lt_mul q.isLt⟩
  have hpair : ∀ p₁ p₂ : Fin M, p₁ ≠ p₂ →
      (Finset.univ.filter fun π : Equiv.Perm (Fin M) => fb (π p₁) = fb (π p₂)).card ≤
        M * (r + l) * (M - 2).factorial := by
    intro p₁ p₂ hne
    have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin M) => fb (π p₁) = fb (π p₂)) ⊆
        (Finset.univ : Finset (Fin L₀)).biUnion fun u =>
          Finset.univ.filter fun π : Equiv.Perm (Fin M) => ∀ p ∈ ({p₁, p₂} : Finset (Fin M)), fb (π p) = u := by
      intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
      rw [Finset.mem_biUnion]
      exact ⟨fb (π p₁), Finset.mem_univ _, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rintro p (rfl | rfl) <;> [rfl; exact hπ.symm]⟩
    calc
      _ ≤ ∑ u : Fin L₀, (Finset.univ.filter fun π : Equiv.Perm (Fin M) =>
            ∀ p ∈ ({p₁, p₂} : Finset (Fin M)), fb (π p) = u).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin L₀, (r + l) ^ 2 * (M - 2).factorial := by
        apply Finset.sum_le_sum; intro u _
        have hb := perm_bucket_card_le fb (fun v => (div_bucket_card rfl hrl v).le) {p₁, p₂} (fun _ => u)
        rwa [Finset.card_pair hne] at hb
      _ = L₀ * ((r + l) ^ 2 * (M - 2).factorial) := by simp
      _ = M * (r + l) * (M - 2).factorial := by dsimp [M]; ring
  let Off := (U ×ˢ U).filter fun pq => pq.1 ≠ pq.2
  have hOff_c : Off.card ≤ r ^ 2 := by
    calc Off.card ≤ (U ×ˢ U).card := Finset.card_filter_le _ _
      _ = U.card * U.card := Finset.card_product _ _
      _ ≤ r * r := Nat.mul_le_mul hUc hUc
      _ = r ^ 2 := (sq r).symm
  have hbad_sub : bad ⊆ Off.biUnion fun pq =>
      Finset.univ.filter fun π : Equiv.Perm (Fin M) => fb (π pq.1) = fb (π pq.2) := by
    intro π hπ
    obtain ⟨p₁, p₂, h1, h2, hne, heq⟩ := (Finset.mem_filter.mp hπ).2
    rw [Finset.mem_biUnion]
    exact ⟨(p₁, p₂), by simp [Off, U, h1, h2, hne], by simp [fb, Fin.ext_iff, heq]⟩
  have hbad_le : bad.card ≤ r ^ 2 * (M * (r + l) * (M - 2).factorial) := by
    calc
      bad.card ≤ ∑ pq ∈ Off, (Finset.univ.filter fun π : Equiv.Perm (Fin M) =>
          fb (π pq.1) = fb (π pq.2)).card :=
        (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
      _ ≤ ∑ _pq ∈ Off, (M * (r + l) * (M - 2).factorial) :=
        Finset.sum_le_sum fun pq hpq => hpair pq.1 pq.2 (Finset.mem_filter.mp hpq).2
      _ = Off.card * (M * (r + l) * (M - 2).factorial) := by simp
      _ ≤ r ^ 2 * (M * (r + l) * (M - 2).factorial) := Nat.mul_le_mul_right _ hOff_c
  have hM2 : 2 ≤ M := by omega
  have hfac : M.factorial = M * (M - 1) * (M - 2).factorial := by
    calc M.factorial = ((M - 2) + 2).factorial := congrArg Nat.factorial (by omega)
      _ = (M - 2 + 2) * (M - 2 + 1) * (M - 2).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]
      _ = M * (M - 1) * (M - 2).factorial := by
        rw [show M - 2 + 2 = M by omega, show M - 2 + 1 = M - 1 by omega]
  have hlt : 4 * r ^ 2 * (r + l) < M - 1 := by
    have h1 : r ^ 2 * (r + l) ≤ 2 * r ^ 3 := by
      have : r ^ 2 * (r + l) ≤ r ^ 2 * (2 * r) := Nat.mul_le_mul_left _ (by omega)
      linarith [show r ^ 2 * (2 * r) = 2 * r ^ 3 by ring]
    have h2 : 4 * r ^ 2 * (r + l) ≤ 8 * r ^ 3 := by linarith only [h1]
    have h3 : 8 * r ^ 3 + 1 < M := hbig
    omega
  rw [hfac]
  calc
    4 * bad.card ≤ 4 * (r ^ 2 * (M * (r + l) * (M - 2).factorial)) := Nat.mul_le_mul_left 4 hbad_le
    _ = M * (4 * r ^ 2 * (r + l)) * (M - 2).factorial := by ring
    _ < M * (M - 1) * (M - 2).factorial :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hlt (by omega)) (Nat.factorial_pos _)


/-- Expectation bound on directed short slot-cycles `shortCycleCount`. -/
private lemma mean_shortCycleCount_le {r l d g : ℕ} (hr : 1 ≤ r) (hrl : 1 ≤ r + l)
    (sz : Fin (d + 1) → ℕ) (hsz_pos : ∀ i, 1 ≤ sz i)
    (hsz : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc)
    (hsz_double : ∀ i : Fin d, sz i.succ ≤ 2 * sz i.castSucc)
    (hg : ∀ i : Fin d, 2 * g ≤ sz i.castSucc) :
    (∑ π : SlotCfg r l d sz, (shortCycleCount (cfgToAssign hrl sz hsz π) g : ℝ)) ≤
      (Fintype.card (SlotCfg r l d sz) : ℝ) * (((d + 1) * g * (8 * r) ^ g : ℕ) : ℝ) := by
  classical
  have hcfg_pos : (0 : ℝ) < (Fintype.card (SlotCfg r l d sz) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hstep : ∀ s : Fin g, 2 ≤ s.val →
      (∑ π : SlotCfg r l d sz,
        ((Finset.univ.filter (IsSlotCycle (cfgToAssign hrl sz hsz π) s.val)).card : ℝ)) /
        (Fintype.card (SlotCfg r l d sz) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * ((8 * r : ℕ) : ℝ) ^ g := by
    intro ⟨s, hsg⟩ hs2
    dsimp only at hs2 ⊢
    -- Valid candidate `(ve)` independent of `π`: injective `v`, injective `e`, matching layers & child.
    let Cand := Fin s → SlotVert sz × SlotEdge r sz
    let nextIdx (k : Fin s) : Fin s := ⟨(k.val + 1) % s, Nat.mod_lt _ (by omega)⟩
    let isValid (ve : Cand) : Prop :=
      Function.Injective (fun k => (ve k).1) ∧
      Function.Injective (fun k => (ve k).2) ∧
      ∀ k : Fin s,
        ((ve k).1.1 = (ve k).2.1.castSucc ∧ edgeCh (ve k).2 = (ve (nextIdx k)).1) ∨
        ((ve (nextIdx k)).1.1 = (ve k).2.1.castSucc ∧ edgeCh (ve k).2 = (ve k).1)
    let validSet : Finset Cand := Finset.univ.filter isValid
    have hswap : ∑ π : SlotCfg r l d sz,
        ((Finset.univ.filter (IsSlotCycle (cfgToAssign hrl sz hsz π) s)).card : ℝ) ≤
        ∑ ve ∈ validSet, ((Finset.univ.filter fun π : SlotCfg r l d sz =>
          IsSlotCycle (cfgToAssign hrl sz hsz π) s ve).card : ℝ) := by
      have heq : ∀ π : SlotCfg r l d sz,
          ((Finset.univ.filter (IsSlotCycle (cfgToAssign hrl sz hsz π) s)).card : ℝ) ≤
          ∑ ve ∈ validSet, if IsSlotCycle (cfgToAssign hrl sz hsz π) s ve then (1 : ℝ) else 0 := by
        intro π; rw [Finset.sum_boole]; norm_cast
        apply Finset.card_le_card; intro ve hve
        obtain ⟨hv, he, hj⟩ := (Finset.mem_filter.mp hve).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, he, fun k => ?_⟩,
          ⟨hv, he, hj⟩⟩
        rcases hj k with ⟨hp, hc⟩ | ⟨hp, hc⟩
        · left; exact ⟨congrArg Sigma.fst hp.symm, hc⟩
        · right; exact ⟨congrArg Sigma.fst hp.symm, hc⟩
      calc _ ≤ ∑ π, ∑ ve ∈ validSet, if IsSlotCycle (cfgToAssign hrl sz hsz π) s ve then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun π _ => heq π
        _ = _ := by rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro ve _; simp [Finset.sum_boole]
    -- Probability of a single valid `ve` being realized.
    have hve_prob : ∀ ve ∈ validSet,
        ((Finset.univ.filter fun π : SlotCfg r l d sz =>
            IsSlotCycle (cfgToAssign hrl sz hsz π) s ve).card : ℝ) /
          (Fintype.card (SlotCfg r l d sz) : ℝ) ≤
        ∏ k : Fin s, (2 / (sz (ve k).2.1.castSucc : ℝ)) := by
      intro ve hve
      obtain ⟨_, he_inj, hlay⟩ := (Finset.mem_filter.mp hve).2
      let E : Finset (SlotEdge r sz) := Finset.univ.image fun k : Fin s => (ve k).2
      have hEc : E.card = s := by
        rw [Finset.card_image_of_injective _ he_inj, Finset.card_univ, Fintype.card_fin]
      let tgt (e : SlotEdge r sz) : Fin (sz e.1.castSucc) :=
        if hm : e ∈ E then
          let k := Classical.choose (Finset.mem_image.mp hm)
          let hk : (ve k).2 = e := (Classical.choose_spec (Finset.mem_image.mp hm)).2
          if hup : (ve k).1.1 = e.1.castSucc then ⟨(ve k).1.2.val, hup ▸ (ve k).1.2.isLt⟩
          else
            have hdn : (ve (nextIdx k)).1.1 = e.1.castSucc := by
              rcases hlay k with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd (hk ▸ h1) hup
              · exact hk ▸ h1
            ⟨(ve (nextIdx k)).1.2.val, hdn ▸ (ve (nextIdx k)).1.2.isLt⟩
        else ⟨0, hsz_pos _⟩
      have hsub : (Finset.univ.filter fun π : SlotCfg r l d sz =>
            IsSlotCycle (cfgToAssign hrl sz hsz π) s ve) ⊆
          Finset.univ.filter fun π : SlotCfg r l d sz =>
            ∀ e ∈ E, cfgToAssign hrl sz hsz π e.1 e.2.1 e.2.2 = tgt e := by
        intro π hπ
        obtain ⟨_, _, hj⟩ := (Finset.mem_filter.mp hπ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩
        set k := Classical.choose (Finset.mem_image.mp he)
        have hk : (ve k).2 = e := (Classical.choose_spec (Finset.mem_image.mp he)).2
        have hjk := hj k
        simp only [tgt, he, ↓reduceDIte]
        by_cases hup : (ve k).1.1 = e.1.castSucc
        · rw [dite_eq_left_of_eq_true (eq_true hup)]
          rcases hjk with ⟨hp, _⟩ | ⟨_, hc⟩
          · rw [hk] at hp; exact Fin.ext (by
              have := congrArg (fun x : SlotVert sz => x.2.val) hp; exact this)
          · exfalso; rw [hk] at hc
            have := congrArg (fun x : SlotVert sz => x.1.val) hc
            simp [edgeCh, hup] at this
        · rw [dite_eq_right_of_eq_false (eq_false hup)]
          rcases hjk with ⟨hp, _⟩ | ⟨hp, _⟩
          · exfalso; rw [hk] at hp
            exact hup (congrArg Sigma.fst hp.symm)
          · rw [hk] at hp; exact Fin.ext (by
              have := congrArg (fun x : SlotVert sz => x.2.val) hp; exact this)
      calc
        _ ≤ ((Finset.univ.filter fun π : SlotCfg r l d sz =>
              ∀ e ∈ E, cfgToAssign hrl sz hsz π e.1 e.2.1 e.2.2 = tgt e).card : ℝ) /
            (Fintype.card (SlotCfg r l d sz) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hcfg_pos.le
        _ ≤ ∏ e ∈ E, (2 / (sz e.1.castSucc : ℝ)) :=
          cfg_edges_prob_le hr hrl sz hsz_pos hsz E (fun i => by rw [hEc]; have := hg i; omega) tgt
        _ = ∏ k : Fin s, (2 / (sz (ve k).2.1.castSucc : ℝ)) :=
          Finset.prod_image fun _ _ _ _ h => he_inj h
    -- Group valid candidates by layer itinerary `it : Fin s → Fin (d + 1)`.
    let itin (ve : Cand) : Fin s → Fin (d + 1) := fun k => (ve k).1.1
    let isItin (it : Fin s → Fin (d + 1)) : Prop :=
      ∀ k : Fin s, (it k).val + 1 = (it (nextIdx k)).val ∨ (it (nextIdx k)).val + 1 = (it k).val
    let Itins : Finset (Fin s → Fin (d + 1)) := Finset.univ.filter isItin
    have hItins_card : Itins.card ≤ (d + 1) * 2 ^ s := by
      rw [show (d + 1) * 2 ^ s = Fintype.card (Fin (d + 1) × (Fin s → Bool)) by simp,
        ← Finset.card_univ]
      apply Finset.card_le_card_of_injOn (fun it =>
        (it ⟨0, by omega⟩, fun k => decide ((it k).val + 1 = (it (nextIdx k)).val)))
      · intro _ _; exact Finset.mem_univ _
      · intro it₁ h1 it₂ h2 heq
        have hi1 : isItin it₁ := (Finset.mem_filter.mp h1).2
        have hi2 : isItin it₂ := (Finset.mem_filter.mp h2).2
        have h0 : it₁ ⟨0, by omega⟩ = it₂ ⟨0, by omega⟩ := congrArg Prod.fst heq
        have hdir : ∀ k : Fin s,
            ((it₁ k).val + 1 = (it₁ (nextIdx k)).val) ↔
              ((it₂ k).val + 1 = (it₂ (nextIdx k)).val) := fun k => by
          simpa using congrFun (congrArg Prod.snd heq) k
        have hval : ∀ m (hm : m < s), (it₁ ⟨m, hm⟩).val = (it₂ ⟨m, hm⟩).val := by
          intro m; induction m with
          | zero => intro _; exact congrArg Fin.val h0
          | succ m ih =>
            intro hm
            have hprev := ih (by omega)
            have hnx : nextIdx ⟨m, by omega⟩ = ⟨m + 1, hm⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hm)
            have hd := hdir ⟨m, by omega⟩; rw [hnx] at hd
            have a1 := hi1 ⟨m, by omega⟩; rw [hnx] at a1
            have a2 := hi2 ⟨m, by omega⟩; rw [hnx] at a2
            omega
        ext k; exact hval k.val k.isLt
    have hve_maps : ∀ ve ∈ validSet, itin ve ∈ Itins := by
      intro ve hve; obtain ⟨_, _, hlay⟩ := (Finset.mem_filter.mp hve).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩
      rcases hlay k with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have := congrArg (fun x : SlotVert sz => x.1.val) h2
        simp [itin, h1, ← this, edgeCh]
      · right; have := congrArg (fun x : SlotVert sz => x.1.val) h2
        simp [itin, h1, ← this, edgeCh]
    have hfiber_le : ∀ it ∈ Itins,
        ∑ ve ∈ validSet.filter (fun ve => itin ve = it),
          ∏ k : Fin s, (2 / (sz (ve k).2.1.castSucc : ℝ)) ≤ ((4 * r : ℕ) : ℝ) ^ s := by
      intro it hit
      let hi : isItin it := (Finset.mem_filter.mp hit).2
      let minLay (k : Fin s) : Fin d :=
        if hup : (it k).val + 1 = (it (nextIdx k)).val then
          ⟨(it k).val, by have := (it (nextIdx k)).isLt; omega⟩
        else ⟨(it (nextIdx k)).val, by
          have hklt := (it k).isLt
          rcases hi k with h1 | h1
          · exact absurd h1 hup
          · omega⟩
      have hfib_card : (validSet.filter (fun ve => itin ve = it)).card ≤
          (∏ k : Fin s, sz (it k)) * r ^ s := by
        rw [show (∏ k : Fin s, sz (it k)) * r ^ s =
            Fintype.card (((k : Fin s) → Fin (sz (it k))) × (Fin s → Fin r)) by
          simp [Fintype.card_pi], ← Finset.card_univ]
        apply Finset.card_le_card_of_injOn (fun ve =>
          (fun k => if h : (ve k).1.1 = it k then ⟨(ve k).1.2.val, h ▸ (ve k).1.2.isLt⟩ else ⟨0, hsz_pos _⟩,
           fun k => (ve k).2.2.2))
        · intro _ _; exact Finset.mem_univ _
        · intro ve₁ h1 ve₂ h2 heq
          obtain ⟨hv1, hit1⟩ := Finset.mem_filter.mp h1
          obtain ⟨hv2, hit2⟩ := Finset.mem_filter.mp h2
          obtain ⟨_, _, hl1⟩ := (Finset.mem_filter.mp hv1).2
          obtain ⟨_, _, hl2⟩ := (Finset.mem_filter.mp hv2).2
          have hv_eq : ∀ k, (ve₁ k).1 = (ve₂ k).1 := fun k => by
            have hk1 : (ve₁ k).1.1 = it k := congrFun hit1 k
            have hk2 : (ve₂ k).1.1 = it k := congrFun hit2 k
            have hu := congrArg Fin.val (congrFun (congrArg Prod.fst heq) k)
            simp only [hk1, hk2, ↓reduceDIte] at hu
            generalize (ve₁ k).1 = v₁ at hk1 hu ⊢
            generalize (ve₂ k).1 = v₂ at hk2 hu ⊢
            rcases v₁ with ⟨i₁, u₁⟩; rcases v₂ with ⟨i₂, u₂⟩
            dsimp only at hk1 hk2 hu
            cases hk1; cases hk2
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hu))
          funext k; refine Prod.ext (hv_eq k) ?_
          have ht_eq : (ve₁ k).2.2.2 = (ve₂ k).2.2.2 := congrFun (congrArg Prod.snd heq) k
          have hch_eq : edgeCh (ve₁ k).2 = edgeCh (ve₂ k).2 := by
            rcases hl1 k with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases hl2 k with ⟨a2, b2⟩ | ⟨a2, b2⟩
            · rw [b1, b2, hv_eq]
            · exfalso
              have c1 := congrArg (fun x : SlotVert sz => x.1.val) b1
              have c2 := congrArg (fun x : SlotVert sz => x.1.val) b2
              have v1 := congrArg (fun x : SlotVert sz => x.1.val) (hv_eq k)
              have v2 := congrArg (fun x : SlotVert sz => x.1.val) (hv_eq (nextIdx k))
              have av1 := congrArg Fin.val a1; have av2 := congrArg Fin.val a2
              simp only [edgeCh, Fin.val_succ, Fin.val_castSucc] at c1 c2 av1 av2; omega
            · exfalso
              have c1 := congrArg (fun x : SlotVert sz => x.1.val) b1
              have c2 := congrArg (fun x : SlotVert sz => x.1.val) b2
              have v1 := congrArg (fun x : SlotVert sz => x.1.val) (hv_eq k)
              have v2 := congrArg (fun x : SlotVert sz => x.1.val) (hv_eq (nextIdx k))
              have av1 := congrArg Fin.val a1; have av2 := congrArg Fin.val a2
              simp only [edgeCh, Fin.val_succ, Fin.val_castSucc] at c1 c2 av1 av2; omega
            · rw [b1, b2, hv_eq]
          generalize (ve₁ k).2 = ee₁ at hch_eq ht_eq ⊢
          generalize (ve₂ k).2 = ee₂ at hch_eq ht_eq ⊢
          rcases ee₁ with ⟨i₁, p₁⟩; rcases ee₂ with ⟨i₂, p₂⟩
          have hi_eq : i₁ = i₂ := Fin.ext (by
            have hv := congrArg (fun x : SlotVert sz => x.1.val) hch_eq
            simp only [edgeCh, Fin.val_succ] at hv; omega)
          subst hi_eq
          have hp1 : p₁.1 = p₂.1 := Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) hch_eq)
          exact Sigma.ext rfl (heq_of_eq (Prod.ext hp1 ht_eq))
      have hterm_eq : ∀ ve ∈ validSet.filter (fun ve => itin ve = it),
          ∏ k : Fin s, (2 / (sz (ve k).2.1.castSucc : ℝ)) =
            ∏ k : Fin s, (2 / (sz (minLay k).castSucc : ℝ)) := by
        intro ve hve
        obtain ⟨hv, hitv⟩ := Finset.mem_filter.mp hve
        obtain ⟨_, _, hlay⟩ := (Finset.mem_filter.mp hv).2
        apply Finset.prod_congr rfl; intro k _
        congr 3; ext
        have hk : (ve k).1.1 = it k := congrFun hitv k
        have hkn : (ve (nextIdx k)).1.1 = it (nextIdx k) := congrFun hitv (nextIdx k)
        rcases hlay k with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hc := congrArg (fun x : SlotVert sz => x.1.val) h2
          simp only [edgeCh, Fin.val_succ, hkn] at hc
          have hup : (it k).val + 1 = (it (nextIdx k)).val := by
            rw [← hk, h1, Fin.val_castSucc, ← hc]
          dsimp only [minLay]; rw [dite_eq_left_of_eq_true (eq_true hup)]
          simp only [Fin.val_castSucc, ← hk, h1]
        · have hc := congrArg (fun x : SlotVert sz => x.1.val) h2
          simp only [edgeCh, Fin.val_succ, hk] at hc
          have hnu : ¬ (it k).val + 1 = (it (nextIdx k)).val := by
            rw [← hkn, h1, Fin.val_castSucc, ← hc]; omega
          dsimp only [minLay]; rw [dite_eq_right_of_eq_false (eq_false hnu)]
          simp only [Fin.val_castSucc, ← hkn, h1]
      have hrat : (∏ k : Fin s, (sz (it k) : ℝ)) *
          ∏ k : Fin s, (2 / (sz (minLay k).castSucc : ℝ)) ≤ (4 : ℝ) ^ s := by
        rw [← Finset.prod_mul_distrib, show (4 : ℝ) ^ s = ∏ _k : Fin s, (4 : ℝ) by simp]
        apply prod_le_prod_nonneg _ (fun k _ => by positivity)
        intro k _
        rw [mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr (hsz_pos _))]
        by_cases hup : (it k).val + 1 = (it (nextIdx k)).val
        · have heq : it k = (minLay k).castSucc := Fin.ext (by simp [minLay, hup])
          rw [heq]; linarith [Nat.cast_nonneg (α := ℝ) (sz (minLay k).castSucc)]
        · have heq : it k = (minLay k).succ := Fin.ext (by
            rcases hi k with h1 | h1
            · exact absurd h1 hup
            · simp [minLay, hup, h1])
          rw [heq]
          have hd2 : (sz (minLay k).succ : ℝ) ≤ 2 * (sz (minLay k).castSucc : ℝ) := by
            exact_mod_cast hsz_double (minLay k)
          linarith only [hd2]
      calc
        _ = ((validSet.filter (fun ve => itin ve = it)).card : ℝ) *
              ∏ k : Fin s, (2 / (sz (minLay k).castSucc : ℝ)) := by
          rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((∏ k : Fin s, sz (it k)) * r ^ s : ℕ) *
              ∏ k : Fin s, (2 / (sz (minLay k).castSucc : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_card) (Finset.prod_nonneg fun _ _ => by positivity)
        _ = (r : ℝ) ^ s * ((∏ k : Fin s, (sz (it k) : ℝ)) *
              ∏ k : Fin s, (2 / (sz (minLay k).castSucc : ℝ))) := by
          push_cast; ring
        _ ≤ (r : ℝ) ^ s * (4 : ℝ) ^ s := mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = ((4 * r : ℕ) : ℝ) ^ s := by rw [← mul_pow]; push_cast; ring
    have hsum_div : (∑ ve ∈ validSet, ((Finset.univ.filter fun π : SlotCfg r l d sz =>
          IsSlotCycle (cfgToAssign hrl sz hsz π) s ve).card : ℝ)) /
          (Fintype.card (SlotCfg r l d sz) : ℝ) ≤
        ((d + 1 : ℕ) : ℝ) * ((8 * r : ℕ) : ℝ) ^ s := by
      rw [Finset.sum_div]
      calc
        _ ≤ ∑ ve ∈ validSet, ∏ k : Fin s, (2 / (sz (ve k).2.1.castSucc : ℝ)) :=
          Finset.sum_le_sum hve_prob
        _ = ∑ it ∈ Itins, ∑ ve ∈ validSet.filter (fun ve => itin ve = it),
              ∏ k : Fin s, (2 / (sz (ve k).2.1.castSucc : ℝ)) :=
          (Finset.sum_fiberwise_of_maps_to hve_maps _).symm
        _ ≤ ∑ _it ∈ Itins, ((4 * r : ℕ) : ℝ) ^ s := Finset.sum_le_sum hfiber_le
        _ = (Itins.card : ℝ) * ((4 * r : ℕ) : ℝ) ^ s := by simp
        _ ≤ (((d + 1) * 2 ^ s : ℕ) : ℝ) * ((4 * r : ℕ) : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hItins_card) (by positivity)
        _ = ((d + 1 : ℕ) : ℝ) * ((8 * r : ℕ) : ℝ) ^ s := by
          push_cast; rw [mul_assoc, ← mul_pow]; congr 2; ring
    have hpow_le : ((8 * r : ℕ) : ℝ) ^ s ≤ ((8 * r : ℕ) : ℝ) ^ g :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 8 * r by omega)) hsg.le
    exact (div_le_div_of_nonneg_right hswap hcfg_pos.le).trans
      (hsum_div.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
  rw [← div_le_iff₀' hcfg_pos, Finset.sum_div]
  simp_rw [shortCycleCount, Nat.cast_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  calc
    ∑ s : Fin g, ∑ π : SlotCfg r l d sz,
        ((if 2 ≤ s.val then (Finset.univ.filter (IsSlotCycle (cfgToAssign hrl sz hsz π) s.val)).card
          else 0 : ℕ) : ℝ) / (Fintype.card (SlotCfg r l d sz) : ℝ) ≤
        ∑ _s : Fin g, (((d + 1 : ℕ) : ℝ) * ((8 * r : ℕ) : ℝ) ^ g) := by
      apply Finset.sum_le_sum; intro s _
      by_cases hs : 2 ≤ s.val
      · simp only [hs, ↓reduceIte, ← Finset.sum_div]; exact hstep s hs
      · simp only [hs, ↓reduceIte, Nat.cast_zero, zero_div, Finset.sum_const_zero]; positivity
    _ = _ := by simp; ring

/-- Markov + union bound: pick a good initial slot configuration `π`. -/
private lemma exists_good_cfg {r l d g : ℕ} (hr : 2 ≤ r) (hl1 : 1 ≤ l) (hlr : l ≤ r)
    (hd : 1 ≤ d) {h θ : ℝ}
    (sz : Fin (d + 1) → ℕ) (hsz_pos : ∀ i, 1 ≤ sz i)
    (hsz : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc)
    (hsz_double : ∀ i : Fin d, sz i.succ ≤ 2 * sz i.castSucc)
    (hsz0_gt : (r + l) * sz 0 < r * sz 1 + r)
    (hbig : 8 * r ^ 3 + 1 < (r + l) * sz 0)
    (hg : ∀ i : Fin d, 2 * g ≤ sz i.castSucc) :
    have hrl : 1 ≤ r + l := by omega
    ∃ π : SlotCfg r l d sz,
      rootZ r l h θ hrl d sz hsz π ≤
        4 * ((Fintype.card (SlotCfg r l d sz) : ℝ)⁻¹ *
          ∑ σ : SlotCfg r l d sz, rootZ r l h θ hrl d sz hsz σ) ∧
      shortCycleCount (cfgToAssign hrl sz hsz π) g ≤ 4 * ((d + 1) * g * (8 * r) ^ g) ∧
      (∀ u : Fin (sz 0), r ≤ upDeg (cfgToAssign hrl sz hsz π) ⟨0, hd⟩ u) ∧
      (∀ (i : Fin d) (u : Fin (sz i.castSucc)), upDeg (cfgToAssign hrl sz hsz π) i u ≤ r + l) := by
  classical
  have hrl : 1 ≤ r + l := by omega
  let Ω := SlotCfg r l d sz
  set NΩ := Fintype.card Ω
  have hNΩ_pos : 0 < NΩ := Fintype.card_pos
  have hNΩ_r : (0 : ℝ) < (NΩ : ℝ) := Nat.cast_pos.mpr hNΩ_pos
  set meanZ := (NΩ : ℝ)⁻¹ * ∑ σ : Ω, rootZ r l h θ hrl d sz hsz σ
  have hmeanZ_pos : 0 < meanZ := mul_pos (inv_pos.mpr hNΩ_r)
    (Finset.sum_pos (fun σ _ => rootZ_pos _ _ _ _ _ _ _ _ σ) Finset.univ_nonempty)
  let badZ : Finset Ω := Finset.univ.filter fun π => 4 * meanZ < rootZ r l h θ hrl d sz hsz π
  have hbadZ : 4 * badZ.card < NΩ := by
    rcases badZ.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty, mul_zero]; exact hNΩ_pos
    · have hlt : (badZ.card : ℝ) * (4 * meanZ) < (NΩ : ℝ) * meanZ := by
        calc
          _ = ∑ _π ∈ badZ, (4 * meanZ) := by simp
          _ < ∑ π ∈ badZ, rootZ r l h θ hrl d sz hsz π :=
            Finset.sum_lt_sum_of_nonempty hne fun π hπ => (Finset.mem_filter.mp hπ).2
          _ ≤ ∑ π : Ω, rootZ r l h θ hrl d sz hsz π :=
            Finset.sum_le_univ_sum_of_nonneg fun π => (rootZ_pos _ _ _ _ _ _ _ _ π).le
          _ = (NΩ : ℝ) * meanZ := by dsimp [meanZ]; field_simp [hNΩ_r.ne']
      have : (4 : ℝ) * (badZ.card : ℝ) < (NΩ : ℝ) := by
        nlinarith only [hlt, hmeanZ_pos]
      exact_mod_cast this
  set Qub : ℕ := (d + 1) * g * (8 * r) ^ g
  let badQ : Finset Ω := Finset.univ.filter fun π => 4 * Qub < shortCycleCount (cfgToAssign hrl sz hsz π) g
  have hbadQ : 4 * badQ.card < NΩ := by
    rcases Nat.eq_zero_or_pos Qub with hQz | hQp
    · have hsum0 : ∑ π : Ω, (shortCycleCount (cfgToAssign hrl sz hsz π) g : ℝ) ≤ (NΩ : ℝ) * (Qub : ℝ) :=
        mean_shortCycleCount_le (by omega) hrl sz hsz_pos hsz hsz_double hg
      rw [hQz, Nat.cast_zero, mul_zero] at hsum0
      have hall0 : ∀ π : Ω, shortCycleCount (cfgToAssign hrl sz hsz π) g = 0 := fun π => by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => Nat.cast_nonneg _).mp
          (le_antisymm hsum0 (Finset.sum_nonneg fun σ _ => Nat.cast_nonneg _)) π (Finset.mem_univ π)
        exact_mod_cast this
      have he : badQ = ∅ := by ext π; simp [badQ, hall0, hQz]
      rw [he, Finset.card_empty, mul_zero]; exact hNΩ_pos
    · rcases badQ.eq_empty_or_nonempty with he | hne
      · rw [he, Finset.card_empty, mul_zero]; exact hNΩ_pos
      · have hQp_r : (0 : ℝ) < (Qub : ℝ) := Nat.cast_pos.mpr hQp
        have hlt : (badQ.card : ℝ) * (4 * (Qub : ℝ)) < (NΩ : ℝ) * (Qub : ℝ) := by
          calc
            _ = ∑ _π ∈ badQ, (4 * (Qub : ℝ)) := by simp
            _ < ∑ π ∈ badQ, (shortCycleCount (cfgToAssign hrl sz hsz π) g : ℝ) :=
              Finset.sum_lt_sum_of_nonempty hne fun π hπ => by
                exact_mod_cast (Finset.mem_filter.mp hπ).2
            _ ≤ ∑ π : Ω, (shortCycleCount (cfgToAssign hrl sz hsz π) g : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun π => Nat.cast_nonneg _
            _ ≤ (NΩ : ℝ) * (Qub : ℝ) := mean_shortCycleCount_le (by omega) hrl sz hsz_pos hsz hsz_double hg
        have : (4 : ℝ) * (badQ.card : ℝ) < (NΩ : ℝ) := by nlinarith only [hlt, hQp_r]
        exact_mod_cast this
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = k + 1 := ⟨d - 1, by omega⟩
  set M0 := (r + l) * sz 0
  let badC0 : Finset (Equiv.Perm (Fin M0)) := Finset.univ.filter fun π₀ =>
    ∃ p₁ p₂ : Fin M0, r * sz 1 ≤ p₁.val ∧ r * sz 1 ≤ p₂.val ∧ p₁ ≠ p₂ ∧
      (π₀ p₁).val / (r + l) = (π₀ p₂).val / (r + l)
  let badC : Finset Ω := Finset.univ.filter fun π => π 0 ∈ badC0
  have hbadC : 4 * badC.card < NΩ := by
    let Ω' := SlotCfg r l k (fun i => sz i.succ)
    have hbc_eq : badC.card = badC0.card * Fintype.card Ω' := by
      rw [show badC0.card * Fintype.card Ω' = (badC0 ×ˢ (Finset.univ : Finset Ω')).card by simp]
      apply Finset.card_bij (fun π _ => splitCfgEquiv π)
      · intro π hπ; exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hπ).2, Finset.mem_univ _⟩
      · intro _ _ _ _ h; exact splitCfgEquiv.injective h
      · rintro ⟨π₀, π'⟩ hp
        refine ⟨splitCfgEquiv.symm (π₀, π'), ?_, splitCfgEquiv.apply_symm_apply _⟩
        simp only [badC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_product.mp hp).1
    have hN_eq : NΩ = M0.factorial * Fintype.card Ω' := by
      rw [show NΩ = Fintype.card Ω from rfl, Fintype.card_congr splitCfgEquiv,
        Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
    have hlt0 := unused_collision_prob_lt hrl hsz0_gt (hsz_pos 0) hbig hlr
    rw [hbc_eq, hN_eq, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hlt0 Fintype.card_pos
  have hlt_tot : (badZ ∪ badQ ∪ badC).card < (Finset.univ : Finset Ω).card := by
    have h1 := (Finset.card_union_le (badZ ∪ badQ) badC).trans
      (Nat.add_le_add_right (Finset.card_union_le badZ badQ) badC.card)
    rw [Finset.card_univ]; omega
  obtain ⟨π, _, hπ_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_tot
  simp only [Finset.mem_union, not_or] at hπ_not
  obtain ⟨⟨hZ, hQ⟩, hC⟩ := hπ_not
  simp only [badZ, badQ, badC, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hZ hQ hC
  refine ⟨π, hZ, hQ, ?_, ?_⟩
  · -- Lower bound on `upDeg` at layer 0: at most 1 of `u`'s `r + l` slots is mapped from an unused index.
    intro u
    let B := Finset.univ.filter fun q : Fin M0 => q.val / (r + l) = u.val
    have hBc : B.card = r + l := by
      simpa [B, Fin.ext_iff] using div_bucket_card (M := M0) (L := sz 0) (K := r + l) rfl hrl u
    let used := B.filter fun q => ((π 0).symm q).val < r * sz 1
    let unused := B.filter fun q => r * sz 1 ≤ ((π 0).symm q).val
    have hsplit : used.card + unused.card = B.card := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := B) (p := fun q => ((π 0).symm q).val < r * sz 1)
      simp_rw [not_lt] at hc; exact hc
    have hunused : unused.card ≤ 1 := by
      rw [Finset.card_le_one]; intro q₁ h1 q₂ h2
      by_contra hne
      apply hC; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (π 0).symm q₁, (π 0).symm q₂, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2,
        fun h => hne ((π 0).symm.injective h), ?_⟩
      change ((π 0) ((π 0).symm q₁)).val / (r + l) = ((π 0) ((π 0).symm q₂)).val / (r + l)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.symm
    let u' : Fin (sz (0 : Fin (k + 1)).castSucc) := u
    have hused_le : used.card ≤ upDeg (cfgToAssign hrl sz hsz π) 0 u' := by
      let f : Fin M0 → Fin (sz (0 : Fin (k + 1)).succ) × Fin r := fun q =>
        (⟨((π 0).symm q).val / r % sz 1, Nat.mod_lt _ (hsz_pos 1)⟩,
         ⟨((π 0).symm q).val % r, Nat.mod_lt _ (by omega)⟩)
      apply Finset.card_le_card_of_injOn f
      · intro q hq
        have hlt : ((π 0).symm q).val < r * sz 1 := (Finset.mem_filter.mp hq).2
        have hqB : q.val / (r + l) = u.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩)
        have hdm : r * (((π 0).symm q).val / r % sz 1) + ((π 0).symm q).val % r = ((π 0).symm q).val := by
          rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hlt), Nat.div_add_mod]
        have hltM : r * (((π 0).symm q).val / r % sz 1) + ((π 0).symm q).val % r < (r + l) * sz 0 :=
          hdm.symm ▸ ((π 0).symm q).isLt
        have harg : (⟨r * (((π 0).symm q).val / r % sz 1) + ((π 0).symm q).val % r, hltM⟩ :
            Fin ((r + l) * sz 0)) = (π 0).symm q := Fin.ext hdm
        exact (congrArg (fun x => ((π 0) x).val / (r + l)) harg).trans
          ((congrArg (fun x : Fin ((r + l) * sz (0 : Fin (k + 1)).castSucc) => x.val / (r + l))
            ((π 0).apply_symm_apply q)).trans hqB)
      · intro q₁ h1 q₂ h2 heq
        have l1 : ((π 0).symm q₁).val < r * sz 1 := (Finset.mem_filter.mp h1).2
        have l2 : ((π 0).symm q₂).val < r * sz 1 := (Finset.mem_filter.mp h2).2
        have hf1 : ((π 0).symm q₁).val / r % sz 1 = ((π 0).symm q₂).val / r % sz 1 :=
          congrArg (fun p => p.1.val) heq
        have hf2 : ((π 0).symm q₁).val % r = ((π 0).symm q₂).val % r :=
          congrArg (fun p => p.2.val) heq
        rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul l1),
          Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul l2)] at hf1
        apply (π 0).symm.injective; apply Fin.ext
        have hd1 := Nat.div_add_mod ((π 0).symm q₁).val r
        have hd2 := Nat.div_add_mod ((π 0).symm q₂).val r
        rw [hf1, hf2] at hd1; omega
    change r ≤ upDeg (cfgToAssign hrl sz hsz π) 0 u'; omega
  · -- Upper bound `upDeg ≤ r + l` for every `i, u`.
    intro i u
    set Mi := (r + l) * sz i.castSucc
    have hBc := div_bucket_card (M := Mi) (L := sz i.castSucc) (K := r + l) rfl hrl u
    refine le_trans ?_ hBc.le
    apply Finset.card_le_card_of_injOn (fun p => (π i) ⟨r * p.1.val + p.2.val, by
      have : r * p.1.val + p.2.val < r * sz i.succ := by
        calc r * p.1.val + p.2.val < r * p.1.val + r := Nat.add_lt_add_left p.2.isLt _
          _ = r * (p.1.val + 1) := by ring
          _ ≤ r * sz i.succ := Nat.mul_le_mul_left r p.1.isLt
      exact lt_of_lt_of_le this (hsz i)⟩)
    · intro p hp
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    · intro ⟨j₁, t₁⟩ _ ⟨j₂, t₂⟩ _ heq
      have hv : r * j₁.val + t₁.val = r * j₂.val + t₂.val := congrArg Fin.val ((π i).injective heq)
      have hj : j₁.val = j₂.val := by
        have h1 := congrArg (· / r) hv
        rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt t₁.isLt, Nat.div_eq_of_lt t₂.isLt, add_zero, add_zero] at h1
        exact h1
      rw [hj] at hv
      exact Prod.ext (Fin.ext hj) (Fin.ext (Nat.add_left_cancel hv))

/-- Short-cycle switching: eliminates all parallel edges and cycles of length `< g`. -/
private lemma noParallel_and_girth_of_shortCycleCount_zero {r d g : ℕ} {sz : Fin (d + 1) → ℕ}
    (hg : 3 ≤ g) {par : SlotAssign r sz} (hQ : shortCycleCount par g = 0) :
    NoParallel par ∧ GirthAtLeast (slotSimple par) g := by
  classical
  have hnone : ∀ s : ℕ, 2 ≤ s → s < g → ∀ ve, ¬ IsSlotCycle par s ve := by
    intro s hs2 hsg ve hve
    have h0 := (Finset.sum_eq_zero_iff).mp hQ ⟨s, hsg⟩ (Finset.mem_univ _)
    simp only [hs2, ↓reduceIte, Finset.card_eq_zero] at h0
    have : ve ∈ Finset.univ.filter (IsSlotCycle par s) := by simp [hve]
    rw [h0] at this; exact Finset.notMem_empty _ this
  constructor
  · intro i j t₁ t₂ heq
    by_contra hne
    let ve : Fin 2 → SlotVert sz × SlotEdge r sz := fun k =>
      if k.val = 0 then (⟨i.castSucc, par i j t₁⟩, ⟨i, j, t₁⟩) else (⟨i.succ, j⟩, ⟨i, j, t₂⟩)
    apply hnone 2 le_rfl (by omega) ve
    refine ⟨?_, ?_, ?_⟩
    · intro k₁ k₂ h; fin_cases k₁ <;> fin_cases k₂ <;> simp [ve] at h ⊢
      all_goals have hv := congrArg Fin.val h.1; simp at hv
    · intro k₁ k₂ h; fin_cases k₁ <;> fin_cases k₂ <;> simp [ve] at h ⊢
      all_goals exact hne (by simpa [eq_comm] using h)
    · intro k; fin_cases k
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨by simp [ve, edgePar, heq], rfl⟩
  · intro v p hp
    by_contra hlt; push Not at hlt
    have hs3 : 3 ≤ p.length := hp.three_le_length
    let s := p.length
    have hv_nodup : p.support.dropLast.Nodup := by
      cases p with
      | nil => simp at hs3
      | @cons _ w _ h q =>
        have hnd : q.support.Nodup := hp.support_nodup
        have hqeq : q.support = q.support.dropLast ++ [v] := by
          have h := List.dropLast_append_getLast q.support_ne_nil
          rw [SimpleGraph.Walk.getLast_support] at h
          exact h.symm
        rw [hqeq, List.nodup_append] at hnd
        rw [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil q.support_ne_nil,
          List.nodup_cons]
        exact ⟨fun hv => hnd.2.2 v hv v (List.mem_singleton.mpr rfl) rfl, hnd.1⟩
    have hv_len : p.support.dropLast.length = s := by
      simp [SimpleGraph.Walk.length_support, s]
    have hadj : ∀ k : Fin s, (slotSimple par).Adj (p.getVert k.val) (p.getVert ((k.val + 1) % s)) := by
      intro k
      by_cases hl : k.val + 1 < s
      · rw [Nat.mod_eq_of_lt hl]; exact p.adj_getVert_succ k.isLt
      · have hk : k.val + 1 = s := by omega
        rw [hk, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
        have hstep := p.adj_getVert_succ k.isLt
        rwa [hk, show p.getVert s = v from p.getVert_length] at hstep
    let ve : Fin s → SlotVert sz × SlotEdge r sz :=
      fun k => (p.getVert k.val, Classical.choose (hadj k))
    have hvinj : Function.Injective (fun k => (ve k).1) := by
      intro k₁ k₂ heq
      have h1 : p.getVert k₁.val = p.support.dropLast[k₁.val]'(by omega) := by
        rw [List.getElem_dropLast, SimpleGraph.Walk.getVert_eq_support_getElem _ k₁.isLt.le]
      have h2 : p.getVert k₂.val = p.support.dropLast[k₂.val]'(by omega) := by
        rw [List.getElem_dropLast, SimpleGraph.Walk.getVert_eq_support_getElem _ k₂.isLt.le]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hv_nodup).mp (h1.symm.trans (heq.trans h2)))
    have heinj : Function.Injective (fun k => (ve k).2) := by
      intro k₁ k₂ heq
      have j₁ := Classical.choose_spec (hadj k₁)
      have j₂ := Classical.choose_spec (hadj k₂)
      dsimp only [ve] at heq; rw [heq] at j₁
      have hpair : (p.getVert k₁.val = p.getVert k₂.val ∧
            p.getVert ((k₁.val + 1) % s) = p.getVert ((k₂.val + 1) % s)) ∨
          (p.getVert k₁.val = p.getVert ((k₂.val + 1) % s) ∧
            p.getVert ((k₁.val + 1) % s) = p.getVert k₂.val) := by
        rcases j₁ with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases j₂ with ⟨a2, b2⟩ | ⟨a2, b2⟩
        · exact Or.inl ⟨a1.symm.trans a2, b1.symm.trans b2⟩
        · exact Or.inr ⟨a1.symm.trans a2, b1.symm.trans b2⟩
        · exact Or.inr ⟨b1.symm.trans b2, a1.symm.trans a2⟩
        · exact Or.inl ⟨b1.symm.trans b2, a1.symm.trans a2⟩
      rcases hpair with ⟨ha, _⟩ | ⟨ha, hb⟩
      · exact hvinj ha
      · have e1 : k₁.val = (k₂.val + 1) % s :=
          congrArg Fin.val (hvinj (a₁ := k₁) (a₂ := ⟨(k₂.val + 1) % s, Nat.mod_lt _ (by omega)⟩) ha)
        have e2 : (k₁.val + 1) % s = k₂.val :=
          congrArg Fin.val (hvinj (a₁ := ⟨(k₁.val + 1) % s, Nat.mod_lt _ (by omega)⟩) (a₂ := k₂) hb)
        have h1lt : k₁.val < s := k₁.isLt; have h2lt : k₂.val < s := k₂.isLt
        have hs3' : 3 ≤ s := hs3
        by_cases hk2 : k₂.val + 1 < s
        · rw [Nat.mod_eq_of_lt hk2] at e1
          by_cases hk1 : k₁.val + 1 < s
          · rw [Nat.mod_eq_of_lt hk1] at e2; omega
          · have : k₁.val + 1 = s := by omega
            rw [this, Nat.mod_self] at e2; omega
        · have : k₂.val + 1 = s := by omega
          rw [this, Nat.mod_self] at e1
          rw [e1, zero_add, Nat.mod_eq_of_lt (by omega)] at e2; omega
    exact hnone s (by omega) hlt ve ⟨hvinj, heinj, fun k => Classical.choose_spec (hadj k)⟩

/-- Eliminate all short slot-cycles (including parallel pairs) by switches. -/
private lemma eliminate_short_cycles {r l d g : ℕ} (hr : 2 ≤ r) (hlr : l ≤ r) (hg : 3 ≤ g)
    {sz : Fin (d + 1) → ℕ} {L₀ : ℕ} (hsz_lo : ∀ i, L₀ ≤ sz i)
    (par₀ : SlotAssign r sz)
    (hup : ∀ (i : Fin d) (u : Fin (sz i.castSucc)), upDeg par₀ i u ≤ r + l)
    (hbudget : g * shortCycleCount par₀ g + 4 * (4 * r) ^ (g + 1) < r * L₀) :
    ∃ par : SlotAssign r sz,
      (∀ (i : Fin d) (u : Fin (sz i.castSucc)), upDeg par i u = upDeg par₀ i u) ∧
      shortCycleCount par g = 0 ∧
      (diffEdges par₀ par).card ≤ 2 * shortCycleCount par₀ g := by
  classical
  -- Strong induction on `q = shortCycleCount par g`.
  suffices ∀ (q : ℕ) (par : SlotAssign r sz),
      shortCycleCount par g = q →
      (∀ i u, upDeg par i u ≤ r + l) →
      g * q + 4 * (4 * r) ^ (g + 1) < r * L₀ →
      ∃ par' : SlotAssign r sz,
        (∀ i u, upDeg par' i u = upDeg par i u) ∧
        shortCycleCount par' g = 0 ∧
        (diffEdges par par').card ≤ 2 * q by
    exact this (shortCycleCount par₀ g) par₀ rfl hup hbudget
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro par hQq hpar_up hbq
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · refine ⟨par, fun _ _ => rfl, hQq, by simp [diffEdges]⟩
    -- Pick a short slot-cycle `(s₀, ve₀)` and its first slot edge `E₁ = ⟨i, e₁⟩`.
    have hex_s : ∃ s ∈ (Finset.univ : Finset (Fin g)),
        (if 2 ≤ s.val then (Finset.univ.filter (IsSlotCycle par s.val)).card else 0) ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by dsimp only [shortCycleCount] at hQq; omega)
    obtain ⟨⟨s₀, hs₀g⟩, _, hsnz⟩ := hex_s
    have hs₀2 : 2 ≤ s₀ := by by_contra h; simp [h] at hsnz
    simp only [hs₀2, ↓reduceIte, ne_eq, Finset.card_eq_zero, ← Finset.nonempty_iff_ne_empty] at hsnz
    obtain ⟨ve₀, hve₀⟩ := hsnz
    have hve₀_cyc : IsSlotCycle par s₀ ve₀ := (Finset.mem_filter.mp hve₀).2
    let E₁ : SlotEdge r sz := (ve₀ ⟨0, by omega⟩).2
    let i : Fin d := E₁.1
    let e₁ : Fin (sz i.succ) × Fin r := E₁.2
    let a : SlotVert sz := edgePar par E₁
    let b : SlotVert sz := edgeCh E₁
    -- Finite BFS balls in `slotSimple par`.
    let G := slotSimple par
    have hdeg_le : ∀ v : SlotVert sz, (G.neighborFinset v).card ≤ 3 * r := by
      intro ⟨iv, uv⟩
      let inc : Finset (SlotEdge r sz) := Finset.univ.filter fun e => edgePar par e = ⟨iv, uv⟩ ∨ edgeCh e = ⟨iv, uv⟩
      have hsub : G.neighborFinset ⟨iv, uv⟩ ⊆ inc.image (fun e =>
          if edgePar par e = ⟨iv, uv⟩ then edgeCh e else edgePar par e) := by
        intro w hw
        obtain ⟨e, he⟩ := (SimpleGraph.mem_neighborFinset G _ _).mp hw
        rw [Finset.mem_image]
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩, by rw [ite_eq_left h1, h2]⟩
        · have hne : edgePar par e ≠ ⟨iv, uv⟩ := by rw [h1]; exact (slotJoins_ne (Or.inr ⟨h1, h2⟩)).symm
          exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩, by rw [ite_eq_right hne, h1]⟩
      have hpar_c : (Finset.univ.filter fun e : SlotEdge r sz => edgePar par e = ⟨iv, uv⟩).card ≤ 2 * r := by
        by_cases hi : iv.val < d
        · let id' : Fin d := ⟨iv.val, hi⟩
          let uv' : Fin (sz id'.castSucc) := uv.cast (congrArg sz (Fin.ext rfl))
          have hle := hpar_up id' uv'
          have hL₀_pos : 1 ≤ L₀ := by
            by_contra h0; have : L₀ = 0 := by omega
            subst this; simp at hbq
          have hc : (Finset.univ.filter fun e : SlotEdge r sz => edgePar par e = ⟨iv, uv⟩).card ≤
              upDeg par id' uv' := by
            apply Finset.card_le_card_of_injOn (fun e =>
              if h : e.1 = id' then ⟨⟨e.2.1.val, by rw [← h]; exact e.2.1.isLt⟩, e.2.2⟩
              else (⟨0, by have := hsz_lo id'.succ; omega⟩, ⟨0, by omega⟩))
            · intro e he
              have hep := (Finset.mem_filter.mp he).2
              have hei : e.1 = id' := Fin.ext (congrArg (fun x : SlotVert sz => x.1.val) hep)
              obtain ⟨i', j', t'⟩ := e; dsimp only at hei hep
              subst hei
              have huv : par id' j' t' = uv' := Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) hep)
              simp [huv]
            · intro ⟨i₁, j₁, t₁⟩ h1 ⟨i₂, j₂, t₂⟩ h2 heq
              have e1 : i₁ = id' := Fin.ext (congrArg (fun x : SlotVert sz => x.1.val) (Finset.mem_filter.mp h1).2)
              have e2 : i₂ = id' := Fin.ext (congrArg (fun x : SlotVert sz => x.1.val) (Finset.mem_filter.mp h2).2)
              subst e1; subst e2
              simp only [↓reduceDIte, Prod.mk.injEq, Fin.mk.injEq] at heq
              congr 1; exact Prod.ext (Fin.ext heq.1) heq.2
          omega
        · have : Finset.univ.filter (fun e : SlotEdge r sz => edgePar par e = ⟨iv, uv⟩) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h
            have h1 := congrArg (fun x : SlotVert sz => x.1.val) h
            have h2 := e.1.isLt
            simp only [edgePar, Fin.val_castSucc] at h1; omega
          simp [this]
      have hch_c : (Finset.univ.filter fun e : SlotEdge r sz => edgeCh e = ⟨iv, uv⟩).card ≤ r := by
        by_cases hi : 1 ≤ iv.val
        · refine le_trans ?_ (by simp : (Finset.univ : Finset (Fin r)).card = r).le
          apply Finset.card_le_card_of_injOn (fun e : SlotEdge r sz => e.2.2)
          · intro _ _; exact Finset.mem_univ _
          · intro ⟨i₁, j₁, t₁⟩ h1 ⟨i₂, j₂, t₂⟩ h2 ht
            have e1 := (Finset.mem_filter.mp h1).2; have e2 := (Finset.mem_filter.mp h2).2
            have hi_eq : i₁ = i₂ := Fin.ext (by
              have a1 := congrArg (fun x : SlotVert sz => x.1.val) e1
              have a2 := congrArg (fun x : SlotVert sz => x.1.val) e2
              simp [edgeCh] at a1 a2; omega)
            subst hi_eq
            have hj_eq : j₁ = j₂ := Fin.ext (by
              have a1 := congrArg (fun x : SlotVert sz => x.2.val) e1
              have a2 := congrArg (fun x : SlotVert sz => x.2.val) e2
              simp [edgeCh] at a1 a2; omega)
            dsimp only at ht; subst hj_eq; subst ht; rfl
        · have : Finset.univ.filter (fun e : SlotEdge r sz => edgeCh e = ⟨iv, uv⟩) = ∅ := by
            ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            intro h; have := congrArg (fun x : SlotVert sz => x.1.val) h
            simp [edgeCh] at this; omega
          simp [this]
      have hinc : inc ⊆ (Finset.univ.filter fun e => edgePar par e = ⟨iv, uv⟩) ∪
          (Finset.univ.filter fun e => edgeCh e = ⟨iv, uv⟩) := by
        intro e he; simpa [inc] using he
      have := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
        ((Finset.card_le_card hinc).trans (Finset.card_union_le _ _)))
      omega
    let ball : SlotVert sz → ℕ → Finset (SlotVert sz) := fun v =>
      Nat.rec {v} (fun _ B => B ∪ B.biUnion fun u => G.neighborFinset u)
    have hball_card : ∀ v t, (ball v t).card ≤ (4 * r) ^ t := by
      intro v t; induction t with
      | zero => simp [ball]
      | succ t ih =>
        have h1 : (ball v (t + 1)).card ≤ (ball v t).card + ∑ u ∈ ball v t, (G.neighborFinset u).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
        have h2 : ∑ u ∈ ball v t, (G.neighborFinset u).card ≤ (ball v t).card * (3 * r) :=
          (Finset.sum_le_sum fun u _ => hdeg_le u).trans (by simp)
        calc (ball v (t + 1)).card ≤ (ball v t).card + (ball v t).card * (3 * r) := by omega
          _ = (ball v t).card * (3 * r + 1) := by ring
          _ ≤ (4 * r) ^ t * (4 * r) := Nat.mul_le_mul ih (by omega)
          _ = (4 * r) ^ (t + 1) := (pow_succ (4 * r) t).symm
    have hwalk_ball : ∀ (v w : SlotVert sz) (p : G.Walk v w), w ∈ ball v p.length := by
      have haux : ∀ (t : ℕ) (x y : SlotVert sz) (wk : G.Walk x y), wk.length ≤ t → x ∈ ball y t := by
        intro t; induction t with
        | zero => intro x y wk h0; cases wk with
          | nil => simp [ball]
          | cons _ _ => simp at h0
        | succ t iht => intro x y wk hrt; cases wk with
          | nil => exact Finset.mem_union_left _ (iht x x .nil (by simp))
          | cons h r' =>
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨_, iht _ y r' (by simp at hrt; omega), (SimpleGraph.mem_neighborFinset G _ _).mpr h.symm⟩)
      exact fun v w p => haux p.length w v p.reverse (by simp)
    let nearV : Finset (SlotVert sz) := ball a g ∪ ball b g
    let nearE : Finset (Fin (sz i.succ) × Fin r) := Finset.univ.filter fun p =>
      (⟨i.castSucc, par i p.1 p.2⟩ : SlotVert sz) ∈ nearV ∨ (⟨i.succ, p.1⟩ : SlotVert sz) ∈ nearV
    have hnearE_le : nearE.card ≤ 4 * (4 * r) ^ (g + 1) := by
      have h1 : (Finset.univ.filter fun p : Fin (sz i.succ) × Fin r =>
          (⟨i.castSucc, par i p.1 p.2⟩ : SlotVert sz) ∈ nearV).card ≤ nearV.card * (r + l) := by
        rw [Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun p : Fin (sz i.succ) × Fin r => (⟨i.castSucc, par i p.1 p.2⟩ : SlotVert sz) ∈ nearV)
          (f := fun p : Fin (sz i.succ) × Fin r => (⟨i.castSucc, par i p.1 p.2⟩ : SlotVert sz))
          (t := nearV) (fun p hp => (Finset.mem_filter.mp hp).2)]
        refine (Finset.sum_le_sum (g := fun _ => r + l) fun v _ => ?_).trans_eq (by simp)
        cases v with | mk iv uv =>
        by_cases hi : iv = i.castSucc
        · subst hi
          refine (Finset.card_le_card fun p hp => ?_).trans (hpar_up i uv)
          have := (Finset.mem_filter.mp hp).2
          simp only [Sigma.mk.inj_iff, true_and] at this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq_of_heq this⟩
        · rw [Finset.card_eq_zero.mpr (by
              ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, h⟩; exact hi (congrArg Sigma.fst h).symm)]
          exact Nat.zero_le _
      have h2 : (Finset.univ.filter fun p : Fin (sz i.succ) × Fin r =>
          (⟨i.succ, p.1⟩ : SlotVert sz) ∈ nearV).card ≤ nearV.card * r := by
        rw [Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun p : Fin (sz i.succ) × Fin r => (⟨i.succ, p.1⟩ : SlotVert sz) ∈ nearV)
          (f := fun p : Fin (sz i.succ) × Fin r => (⟨i.succ, p.1⟩ : SlotVert sz))
          (t := nearV) (fun p hp => (Finset.mem_filter.mp hp).2)]
        refine (Finset.sum_le_sum (g := fun _ => r) fun v _ => ?_).trans_eq (by simp)
        cases v with | mk iv uv =>
        by_cases hi : iv = i.succ
        · subst hi
          refine le_trans ?_ (by simp : (Finset.univ : Finset (Fin r)).card = r).le
          apply Finset.card_le_card_of_injOn (fun p : Fin (sz i.succ) × Fin r => p.2)
          · intro _ _; exact Finset.mem_univ _
          · intro ⟨j₁, t₁⟩ a1 ⟨j₂, t₂⟩ a2 ht
            have x1 := (Finset.mem_filter.mp a1).2; have x2 := (Finset.mem_filter.mp a2).2
            simp only [Sigma.mk.inj_iff, true_and] at x1 x2
            exact Prod.ext ((eq_of_heq x1).trans (eq_of_heq x2).symm) ht
        · rw [Finset.card_eq_zero.mpr (by
              ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, h⟩; exact hi (congrArg Sigma.fst h).symm)]
          exact Nat.zero_le _
      have hnv : nearV.card ≤ 2 * (4 * r) ^ g := by
        have := (Finset.card_union_le (ball a g) (ball b g)); linarith [hball_card a g, hball_card b g]
      have hsub : nearE ⊆ (Finset.univ.filter fun p : Fin (sz i.succ) × Fin r =>
            (⟨i.castSucc, par i p.1 p.2⟩ : SlotVert sz) ∈ nearV) ∪
          (Finset.univ.filter fun p : Fin (sz i.succ) × Fin r =>
            (⟨i.succ, p.1⟩ : SlotVert sz) ∈ nearV) := fun p hp => by simpa [nearE] using hp
      have htot := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have : 2 * (4 * r) ^ g * (3 * r) ≤ 4 * (4 * r) ^ (g + 1) := by rw [pow_succ]; nlinarith
      nlinarith
    let dirtyE : Finset (SlotEdge r sz) :=
      Finset.univ.filter fun e => ∃ (s : Fin g), 2 ≤ s.val ∧ ∃ ve, IsSlotCycle par s.val ve ∧ ∃ k, (ve k).2 = e
    have hdirty_le : dirtyE.card ≤ g * q := by
      let cov := (Finset.univ : Finset (Fin g)).biUnion fun s =>
        if 2 ≤ s.val then
          (Finset.univ.filter (IsSlotCycle par s.val)).biUnion fun ve =>
            Finset.univ.image fun k : Fin s.val => (ve k).2
        else ∅
      have hsub : dirtyE ⊆ cov := by
        intro e he; obtain ⟨s, hs, ve, hve, k, rfl⟩ := (Finset.mem_filter.mp he).2
        refine Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, ?_⟩
        simp only [hs, ↓reduceIte, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        exact ⟨ve, hve, k, rfl⟩
      calc
        dirtyE.card ≤ cov.card := Finset.card_le_card hsub
        _ ≤ ∑ s : Fin g, (if 2 ≤ s.val then
              (Finset.univ.filter (IsSlotCycle par s.val)).biUnion fun ve =>
                Finset.univ.image fun k : Fin s.val => (ve k).2 else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ s : Fin g, g * (if 2 ≤ s.val then (Finset.univ.filter (IsSlotCycle par s.val)).card else 0) := by
          apply Finset.sum_le_sum; intro s _
          split_ifs with hs
          · refine Finset.card_biUnion_le.trans ?_
            calc _ ≤ ∑ _ve ∈ Finset.univ.filter (IsSlotCycle par s.val), g :=
                  Finset.sum_le_sum fun ve _ => Finset.card_image_le.trans (by simp [s.isLt.le])
              _ = _ := by simp [mul_comm]
          · simp
        _ = g * q := by rw [← Finset.mul_sum]; exact congrArg (g * ·) hQq
    let dirtyI : Finset (Fin (sz i.succ) × Fin r) := Finset.univ.filter fun p => (⟨i, p⟩ : SlotEdge r sz) ∈ dirtyE
    have hdirtyI_le : dirtyI.card ≤ g * q := by
      refine (Finset.card_le_card_of_injOn (fun p => (⟨i, p⟩ : SlotEdge r sz))
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ h => by simp only [Sigma.mk.inj_iff, true_and] at h; exact eq_of_heq h)).trans hdirty_le
    have hlt_pair : (dirtyI ∪ nearE).card < (Finset.univ : Finset (Fin (sz i.succ) × Fin r)).card := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      have h1 := (Finset.card_union_le dirtyI nearE)
      have h2 : r * L₀ ≤ sz i.succ * r := by rw [mul_comm (sz i.succ) r]; exact Nat.mul_le_mul_left r (hsz_lo _)
      omega
    obtain ⟨e₂, _, he₂⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_pair
    simp only [Finset.mem_union, not_or] at he₂
    let E₂ : SlotEdge r sz := ⟨i, e₂⟩
    let a' : SlotVert sz := edgePar par E₂
    let b' : SlotVert sz := edgeCh E₂
    have hclean : ∀ (s : ℕ), 2 ≤ s → s < g → ∀ ve, IsSlotCycle par s ve → ∀ k, (ve k).2 ≠ E₂ := by
      intro s hs2 hsg ve hve k hk
      exact he₂.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨s, hsg⟩, hs2, ve, hve, k, hk⟩⟩)
    have hfar : ∀ x y : SlotVert sz, (x = a ∨ x = b) → (y = a' ∨ y = b') →
        ∀ p : G.Walk x y, g < p.length := by
      intro x y hx hy p
      by_contra hle; push Not at hle
      have hball_mono : ∀ v t₁ t₂, t₁ ≤ t₂ → ball v t₁ ⊆ ball v t₂ := by
        intro v t₁ t₂ ht; induction ht with
        | refl => exact Finset.Subset.refl _
        | step _ iht => exact iht.trans Finset.subset_union_left
      have hm : y ∈ ball x g := hball_mono x p.length g hle (hwalk_ball x y p)
      have hny : y ∈ nearV := by
        rcases hx with rfl | rfl
        · exact Finset.mem_union_left _ hm
        · exact Finset.mem_union_right _ hm
      refine he₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      rcases hy with rfl | rfl
      · exact Or.inl hny
      · exact Or.inr hny
    have hfar_sym : ∀ y x : SlotVert sz, (x = a ∨ x = b) → (y = a' ∨ y = b') →
        ∀ p : G.Walk y x, g < p.length := fun y x hx hy p => by
      simpa using hfar x y hx hy p.reverse
    have hab_disj : a ≠ a' ∧ a ≠ b' ∧ b ≠ a' ∧ b ≠ b' := by
      refine ⟨fun h => by have := hfar a a' (Or.inl rfl) (Or.inl rfl) ((.nil : G.Walk a a).copy rfl h); simp at this,
        fun h => by have := hfar a b' (Or.inl rfl) (Or.inr rfl) ((.nil : G.Walk a a).copy rfl h); simp at this,
        fun h => by have := hfar b a' (Or.inr rfl) (Or.inl rfl) ((.nil : G.Walk b b).copy rfl h); simp at this,
        fun h => by have := hfar b b' (Or.inr rfl) (Or.inr rfl) ((.nil : G.Walk b b).copy rfl h); simp at this⟩
    have hE_ne : E₁ ≠ E₂ := fun h => hab_disj.1 (congrArg (edgePar par) h)
    have hab'_ne : a' ≠ b' := slotJoins_ne (Or.inl ⟨rfl, rfl⟩)
    let par' := switchAssign par i e₁ e₂
    -- No short slot-cycle in `par'` uses `E₁` or `E₂`.
    have hno_new : ∀ (s : ℕ), 2 ≤ s → s < g → ∀ ve, IsSlotCycle par' s ve →
        ∀ k, (ve k).2 ≠ E₁ ∧ (ve k).2 ≠ E₂ := by
      intro s hs2 hsg ve hve
      obtain ⟨hvinj, heinj, hjoins⟩ := hve
      let idx (m : ℕ) : Fin s := ⟨m % s, Nat.mod_lt _ (by omega)⟩
      let w (m : ℕ) : SlotVert sz := (ve (idx m)).1
      let ed (m : ℕ) : SlotEdge r sz := (ve (idx m)).2
      have hseg_walk : ∀ (st len : ℕ), (∀ m < len, ed (st + m) ≠ E₁ ∧ ed (st + m) ≠ E₂) →
          ∃ p : G.Walk (w st) (w (st + len)), p.length = len := by
        intro st len; induction len generalizing st with
        | zero => intro _; exact ⟨.nil, rfl⟩
        | succ m ihm =>
          intro hav
          have h0 := hav 0 (by omega); simp only [add_zero] at h0
          have hj0 := hjoins (idx st)
          have hnx : (⟨((idx st).val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) = idx (st + 1) :=
            Fin.ext (by simp [idx, Nat.add_mod])
          rw [hnx] at hj0
          have hadj : G.Adj (w st) (w (st + 1)) := ⟨ed st, by
            have hep := switchAssign_eq_of_ne par i e₁ e₂ (ed st) h0.1 h0.2
            dsimp only [slotJoins, par', w, ed] at hj0 ⊢
            rwa [hep] at hj0⟩
          obtain ⟨q, hq⟩ := ihm (st + 1) (fun t ht => by
            rw [show st + 1 + t = st + (t + 1) by omega]; exact hav (t + 1) (by omega))
          exact ⟨.cons hadj (q.copy rfl (by congr 1; omega)), by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hq]⟩
      have hseg_cyc : ∀ (st len : ℕ), 1 ≤ len → len + 1 < g → len + 1 ≤ s →
          (∀ m < len, ed (st + m) ≠ E₁ ∧ ed (st + m) ≠ E₂) →
          slotJoins par E₂ (w (st + len)) (w st) → False := by
        intro st len hl1 hlg hls hav hclose
        let ve' : Fin (len + 1) → SlotVert sz × SlotEdge r sz := fun m =>
          if m.val < len then ve (idx (st + m.val)) else (w (st + len), E₂)
        have hmod_inj : ∀ a b : ℕ, a ≤ len → b ≤ len → idx (st + a) = idx (st + b) → a = b := by
          intro a₁ b₁ ha hb heq
          have hv : (st + a₁) % s = (st + b₁) % s := congrArg Fin.val heq
          rcases le_total a₁ b₁ with hab | hba
          · have hdvd : s ∣ (b₁ - a₁) := by
              have := (Nat.modEq_iff_dvd' (show st + a₁ ≤ st + b₁ by omega)).mp hv
              rwa [show st + b₁ - (st + a₁) = b₁ - a₁ by omega] at this
            rcases Nat.eq_zero_or_pos (b₁ - a₁) with hz | hp
            · omega
            · exact absurd (Nat.le_of_dvd hp hdvd) (by omega)
          · have hdvd : s ∣ (a₁ - b₁) := by
              have := (Nat.modEq_iff_dvd' (show st + b₁ ≤ st + a₁ by omega)).mp hv.symm
              rwa [show st + a₁ - (st + b₁) = a₁ - b₁ by omega] at this
            rcases Nat.eq_zero_or_pos (a₁ - b₁) with hz | hp
            · omega
            · exact absurd (Nat.le_of_dvd hp hdvd) (by omega)
        apply hclean (len + 1) (by omega) hlg ve' _ ⟨len, by omega⟩
        · simp [ve']
        · refine ⟨?_, ?_, ?_⟩
          · intro m₁ m₂ h
            have hf : ∀ m : Fin (len + 1), (ve' m).1 = w (st + m.val) := fun m => by
              dsimp only [ve']; split_ifs with hm
              · rfl
              · rw [show m.val = len by omega]
            dsimp only at h
            rw [hf, hf] at h; exact Fin.ext (hmod_inj _ _ (by omega) (by omega) (hvinj h))
          · intro m₁ m₂ h
            dsimp only [ve'] at h
            by_cases c₁ : m₁.val < len <;> by_cases c₂ : m₂.val < len
            · simp only [c₁, c₂, ↓reduceIte] at h
              exact Fin.ext (hmod_inj _ _ (by omega) (by omega) (heinj h))
            · simp only [c₁, c₂, ↓reduceIte] at h; exact absurd h (hav _ c₁).2
            · simp only [c₁, c₂, ↓reduceIte] at h; exact absurd h.symm (hav _ c₂).2
            · exact Fin.ext (by omega)
          · intro m
            have hf : ∀ t : Fin (len + 1), (ve' t).1 = w (st + t.val) := fun t => by
              dsimp only [ve']; split_ifs with ht
              · rfl
              · rw [show t.val = len by omega]
            rw [hf, hf]
            by_cases hm : m.val < len
            · dsimp only [ve']; rw [ite_eq_left hm]
              have hmod : (m.val + 1) % (len + 1) = m.val + 1 := Nat.mod_eq_of_lt (by omega)
              rw [hmod]
              have hj := hjoins (idx (st + m.val))
              have hnx : (⟨((idx (st + m.val)).val + 1) % s, Nat.mod_lt _ (by omega)⟩ : Fin s) =
                  idx (st + (m.val + 1)) := Fin.ext (by dsimp only [idx]; rw [Nat.mod_add_mod, add_assoc])
              rw [hnx] at hj
              have hep := switchAssign_eq_of_ne par i e₁ e₂ (ed (st + m.val)) (hav _ hm).1 (hav _ hm).2
              dsimp only [slotJoins, par', w] at hj ⊢
              rwa [hep] at hj
            · have hml : m.val = len := by omega
              dsimp only [ve']; rw [ite_eq_right hm]
              rw [hml, Nat.mod_self, add_zero]
              exact hclose
      have hidx_ne : ∀ (k₁ : Fin s) (t : ℕ), 1 ≤ t → t < s → idx (k₁.val + t) ≠ k₁ := by
        intro k₁ t ht1 hts heq
        have hv : (k₁.val + t) % s = k₁.val % s := (congrArg Fin.val heq).trans (Nat.mod_eq_of_lt k₁.isLt).symm
        have hdvd : s ∣ t := by
          have := (Nat.modEq_iff_dvd' (show k₁.val ≤ k₁.val + t by omega)).mp hv.symm
          rwa [Nat.add_sub_cancel_left] at this
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hnot1 : ∀ k₁ : Fin s, (ve k₁).2 ≠ E₁ := by
        intro k₁ hk₁
        have hws : w (k₁.val + s) = (ve k₁).1 :=
          congrArg (fun j => (ve j).1) (Fin.ext (by dsimp [idx]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt k₁.isLt]))
        have hj1 : slotJoins par' E₁ (w k₁.val) (w (k₁.val + 1)) := by
          have := hjoins k₁
          rw [hk₁] at this
          have h1 : idx k₁.val = k₁ := Fin.ext (Nat.mod_eq_of_lt k₁.isLt)
          have h2 : idx (k₁.val + 1) = ⟨(k₁.val + 1) % s, Nat.mod_lt _ (by omega)⟩ := rfl
          simpa [w, h1, h2] using this
        have hJ1 : (w k₁.val = a' ∧ w (k₁.val + 1) = b) ∨ (w k₁.val = b ∧ w (k₁.val + 1) = a') := by
          have hE1 : E₁ = ⟨i, e₁⟩ := rfl
          rw [hE1, slotJoins] at hj1
          dsimp only [par', a', b, E₂, E₁] at hj1 ⊢
          rw [switchAssign_e1] at hj1
          exact hj1.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)
        by_cases hex2 : ∃ k₂ : Fin s, (ve k₂).2 = E₂
        · obtain ⟨k₂, hk₂⟩ := hex2
          have hk12 : k₁ ≠ k₂ := fun h => hE_ne (hk₁.symm.trans (h ▸ hk₂))
          let p := (k₂.val + s - k₁.val) % s
          have hp1 : 1 ≤ p := by
            by_contra hz; have hp0 : p = 0 := by omega
            have hdvd : s ∣ (k₂.val + s - k₁.val) := Nat.dvd_of_mod_eq_zero hp0
            apply hk12; apply Fin.ext
            rcases le_or_gt k₁.val k₂.val with hle | hgt
            · rw [show k₂.val + s - k₁.val = (k₂.val - k₁.val) + s by omega,
                Nat.dvd_add_left (dvd_refl s)] at hdvd
              rcases Nat.eq_zero_or_pos (k₂.val - k₁.val) with h | h
              · omega
              · exact absurd (Nat.le_of_dvd h hdvd) (by omega)
            · exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
          have hps : p < s := Nat.mod_lt _ (by omega)
          have hkp : idx (k₁.val + p) = k₂ := Fin.ext (by
            dsimp [idx, p]
            rw [Nat.add_mod_mod, show k₁.val + (k₂.val + s - k₁.val) = k₂.val + s by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k₂.isLt])
          have hj2 : slotJoins par' E₂ (w (k₁.val + p)) (w (k₁.val + p + 1)) := by
            have := hjoins k₂; rw [hk₂] at this
            have h2 : idx (k₁.val + p + 1) = ⟨(k₂.val + 1) % s, Nat.mod_lt _ (by omega)⟩ := by
              ext; dsimp [idx]; rw [← congrArg Fin.val hkp]; dsimp [idx]; simp [Nat.add_mod]
            simpa [w, hkp, h2] using this
          have hJ2 : (w (k₁.val + p) = a ∧ w (k₁.val + p + 1) = b') ∨
              (w (k₁.val + p) = b' ∧ w (k₁.val + p + 1) = a) := by
            have hE2 : E₂ = ⟨i, e₂⟩ := rfl
            rw [hE2, slotJoins] at hj2
            dsimp only [par', a, b', E₁] at hj2 ⊢
            rw [switchAssign_e2] at hj2
            exact hj2.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)
          have hav1 : ∀ m < p - 1, ed (k₁.val + 1 + m) ≠ E₁ ∧ ed (k₁.val + 1 + m) ≠ E₂ := by
            intro m hm; constructor
            · intro h; exact hidx_ne k₁ (1 + m) (by omega) (by omega)
                (by rw [← add_assoc]; exact heinj (h.trans hk₁.symm))
            · intro h
              have := heinj (h.trans hk₂.symm)
              rw [← hkp] at this
              have hm1 : idx (k₁.val + (1 + m)) = idx (k₁.val + p) := by simpa [add_assoc] using this
              have := congrArg Fin.val hm1
              dsimp [idx] at this
              have hdvd : s ∣ (p - (1 + m)) := by
                have h' := (Nat.modEq_iff_dvd' (show k₁.val + (1 + m) ≤ k₁.val + p by omega)).mp this
                rwa [show k₁.val + p - (k₁.val + (1 + m)) = p - (1 + m) by omega] at h'
              exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
          have hav2 : ∀ m < s - 1 - p, ed (k₁.val + p + 1 + m) ≠ E₁ ∧ ed (k₁.val + p + 1 + m) ≠ E₂ := by
            intro m hm; constructor
            · intro h; exact hidx_ne k₁ (p + 1 + m) (by omega) (by omega)
                (by rw [show k₁.val + (p + 1 + m) = k₁.val + p + 1 + m by omega]; exact heinj (h.trans hk₁.symm))
            · intro h; exact hidx_ne k₂ (1 + m) (by omega) (by omega) (by
                have heq : idx (k₂.val + (1 + m)) = idx (k₁.val + p + 1 + m) := by
                  ext; dsimp only [idx]
                  have hk2v : (k₁.val + p) % s = k₂.val := congrArg Fin.val hkp
                  rw [← hk2v, Nat.mod_add_mod, show k₁.val + p + (1 + m) = k₁.val + p + 1 + m by omega]
                rw [heq]; exact heinj (h.trans hk₂.symm))
          have hw_end : w (k₁.val + p + 1 + (s - 1 - p)) = w k₁.val :=
            congrArg (fun j => (ve j).1) (Fin.ext (by
              dsimp only [idx]
              rw [show k₁.val + p + 1 + (s - 1 - p) = k₁.val + s by omega, Nat.add_mod_right]))
          have hw_mid : w (k₁.val + 1 + (p - 1)) = w (k₁.val + p) := by
            congr 1; omega
          rcases hJ1 with ⟨u0, u1⟩ | ⟨u0, u1⟩ <;> rcases hJ2 with ⟨up, up1⟩ | ⟨up, up1⟩
          · have hl : 1 ≤ s - 1 - p := by
              by_contra hz; have : s - 1 - p = 0 := by omega
              rw [this, add_zero, up1, u0] at hw_end; exact hab'_ne hw_end.symm
            exact hseg_cyc (k₁.val + p + 1) (s - 1 - p) hl (by omega) (by omega) hav2
              (by rw [hw_end, u0, up1]; exact Or.inl ⟨rfl, rfl⟩)
          · obtain ⟨wk, hwk⟩ := hseg_walk (k₁.val + 1) (p - 1) hav1
            have hlen := hfar b b' (Or.inr rfl) (Or.inr rfl) (wk.copy u1 (hw_mid.trans up))
            rw [SimpleGraph.Walk.length_copy] at hlen; omega
          · obtain ⟨wk, hwk⟩ := hseg_walk (k₁.val + 1) (p - 1) hav1
            have hlen := hfar_sym a' a (Or.inl rfl) (Or.inl rfl) (wk.copy u1 (hw_mid.trans up))
            rw [SimpleGraph.Walk.length_copy] at hlen; omega
          · have hl : 1 ≤ p - 1 := by
              by_contra hz; have : p - 1 = 0 := by omega
              rw [this, add_zero, u1, up] at hw_mid; exact hab'_ne hw_mid
            exact hseg_cyc (k₁.val + 1) (p - 1) hl (by omega) (by omega) hav1
              (by rw [hw_mid, up, u1]; exact Or.inr ⟨rfl, rfl⟩)
        · push Not at hex2
          obtain ⟨wk, hwk⟩ := hseg_walk (k₁.val + 1) (s - 1) (fun m hm =>
            ⟨fun h => hidx_ne k₁ (1 + m) (by omega) (by omega)
              (by rw [← add_assoc]; exact heinj (h.trans hk₁.symm)), hex2 _⟩)
          have hwe : w (k₁.val + 1 + (s - 1)) = w k₁.val :=
            congrArg (fun j => (ve j).1) (Fin.ext (by
              dsimp only [idx]
              rw [show k₁.val + 1 + (s - 1) = k₁.val + s by omega, Nat.add_mod_right]))
          rcases hJ1 with ⟨u0, u1⟩ | ⟨u0, u1⟩
          · have hlen := hfar b a' (Or.inr rfl) (Or.inl rfl) (wk.copy u1 (hwe.trans u0))
            rw [SimpleGraph.Walk.length_copy] at hlen; omega
          · have hlen := hfar_sym a' b (Or.inr rfl) (Or.inl rfl) (wk.copy u1 (hwe.trans u0))
            rw [SimpleGraph.Walk.length_copy] at hlen; omega
      intro k; refine ⟨hnot1 k, fun hk₂ => ?_⟩
      -- Symmetric 1-edge case for `E₂` (since `E₁` never appears!).
      have hws : w (k.val + s) = w k.val :=
        congrArg (fun j => (ve j).1) (Fin.ext (by dsimp only [idx]; rw [Nat.add_mod_right]))
      have hj2 : (w k.val = a ∧ w (k.val + 1) = b') ∨ (w k.val = b' ∧ w (k.val + 1) = a) := by
        have hj := hjoins k; rw [hk₂] at hj
        have h1' : (ve k).1 = w k.val := congrArg (fun j => (ve j).1) (Fin.ext (Nat.mod_eq_of_lt k.isLt)).symm
        have hE2 : E₂ = ⟨i, e₂⟩ := rfl
        rw [hE2, slotJoins] at hj
        dsimp only [par', a, b', E₁] at hj ⊢
        rw [switchAssign_e2, h1'] at hj
        exact hj.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)
      obtain ⟨wk, hwk⟩ := hseg_walk (k.val + 1) (s - 1) (fun m hm =>
        ⟨hnot1 _, fun h => hidx_ne k (1 + m) (by omega) (by omega)
          (by rw [← add_assoc]; exact heinj (h.trans hk₂.symm))⟩)
      have hwe : w (k.val + 1 + (s - 1)) = w k.val := by
        rw [show k.val + 1 + (s - 1) = k.val + s by omega, hws]
      rcases hj2 with ⟨u0, u1⟩ | ⟨u0, u1⟩
      · have hlen := hfar_sym b' a (Or.inl rfl) (Or.inr rfl) (wk.copy u1 (hwe.trans u0))
        rw [SimpleGraph.Walk.length_copy] at hlen; omega
      · have hlen := hfar a b' (Or.inl rfl) (Or.inr rfl) (wk.copy u1 (hwe.trans u0))
        rw [SimpleGraph.Walk.length_copy] at hlen; omega
    -- Hence `shortCycleCount par' g < shortCycleCount par g = q`.
    have hsub_cyc : ∀ (s : Fin g), 2 ≤ s.val →
        Finset.univ.filter (IsSlotCycle par' s.val) ⊆ Finset.univ.filter (IsSlotCycle par s.val) := by
      intro s hs ve hve
      have hc := (Finset.mem_filter.mp hve).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.1, hc.2.1, fun k => ?_⟩
      have hne := hno_new s.val hs s.isLt ve hc k
      have hep := switchAssign_eq_of_ne par i e₁ e₂ (ve k).2 hne.1 hne.2
      simpa [slotJoins, par', hep] using hc.2.2 k
    have hssub : Finset.univ.filter (IsSlotCycle par' s₀) ⊂ Finset.univ.filter (IsSlotCycle par s₀) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_cyc ⟨s₀, hs₀g⟩ hs₀2, fun heq => ?_⟩
      have hm : ve₀ ∈ Finset.univ.filter (IsSlotCycle par' s₀) := by
        rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hve₀_cyc⟩
      exact (hno_new s₀ hs₀2 hs₀g ve₀ (Finset.mem_filter.mp hm).2 ⟨0, by omega⟩).1 rfl
    have hQlt : shortCycleCount par' g < q := by
      rw [← hQq]; dsimp only [shortCycleCount]
      apply Finset.sum_lt_sum
      · intro s _; split_ifs with hs
        · exact Finset.card_le_card (hsub_cyc s hs)
        · exact le_rfl
      · refine ⟨⟨s₀, hs₀g⟩, Finset.mem_univ _, ?_⟩
        simp only [hs₀2, ↓reduceIte]; exact Finset.card_lt_card hssub
    obtain ⟨par_f, hf_up, hf_Q, hf_diff⟩ := ih (shortCycleCount par' g) hQlt par' rfl
      (fun i' u => by rw [upDeg_switch]; exact hpar_up i' u) (by nlinarith)
    refine ⟨par_f, fun i' u => (hf_up i' u).trans (upDeg_switch par i e₁ e₂ i' u), hf_Q, ?_⟩
    have htri : diffEdges par par_f ⊆ diffEdges par par' ∪ diffEdges par' par_f := by
      intro e he; simp only [diffEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
      by_cases h : par e.1 e.2.1 e.2.2 = par' e.1 e.2.1 e.2.2
      · exact Or.inr (h ▸ he)
      · exact Or.inl h
    have hd1 : (diffEdges par par').card ≤ 2 := by
      simpa [diffEdges] using diffEdges_switch_le par par i e₁ e₂
    have := (Finset.card_le_card htri).trans (Finset.card_union_le _ _)
    omega

/-- In a finite graph, any nonempty adjacency-closed set of min degree `≥ 2` contains a non-bridge edge. -/
private lemma exists_nonbridge_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Set V) {v₀ : V} (hv₀ : v₀ ∈ S)
    (hclosed : ∀ x ∈ S, ∀ y : V, G.Adj x y → y ∈ S)
    (hdeg : ∀ x ∈ S, 2 ≤ (open Classical in (G.neighborFinset x).card)) :
    ∃ x y : V, x ∈ S ∧ y ∈ S ∧ G.Adj x y ∧ (G.deleteEdges {s(x, y)}).Reachable y x := by
  classical
  let lens : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ (w : V) (q : G.Walk w v₀), q.IsPath ∧ q.length = m
  have hne : lens.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), v₀, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩⟩
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image lens id hne
  obtain ⟨w, q, hqp, hql⟩ := (Finset.mem_filter.mp hm_mem).2
  have hw_in : ∀ (a b : V) (r : G.Walk a b), b ∈ S → a ∈ S := by
    intro a b r; induction r with
    | nil => exact id
    | cons h _ ih => intro hb; exact hclosed _ (ih hb) _ h.symm
  have hwS : w ∈ S := hw_in w v₀ q hv₀
  cases q with
  | nil =>
    have h2 := hdeg v₀ hv₀
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v₀).card by omega)
    have hadj : G.Adj y v₀ := ((SimpleGraph.mem_neighborFinset G _ _).mp hy).symm
    have hpath : (SimpleGraph.Walk.cons hadj .nil).IsPath :=
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
    have hmem1 : 1 ∈ lens := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hpath.length_lt; omega), y, _, hpath, rfl⟩
    have := hm_max 1 hmem1; simp at hql this; omega
  | @cons _ u _ hwu q' =>
    have h2 := hdeg w hwS
    obtain ⟨y, hy_mem, hyu⟩ := Finset.exists_mem_ne (show 1 < (G.neighborFinset w).card by omega) u
    have hwy : G.Adj w y := (SimpleGraph.mem_neighborFinset G _ _).mp hy_mem
    have hy_in_sup : y ∈ (SimpleGraph.Walk.cons hwu q').support := by
      by_contra hnout
      have hpath : (SimpleGraph.Walk.cons hwy.symm (SimpleGraph.Walk.cons hwu q')).IsPath :=
        SimpleGraph.Walk.IsPath.cons hqp hnout
      have hmem : m + 1 ∈ lens := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hpath.length_lt; simp [hql] at this; omega),
          y, _, hpath, by simp [hql]⟩
      have := hm_max (m + 1) hmem; simp at this
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy_in_sup
    have hy_q' : y ∈ q'.support := hy_in_sup.resolve_left hwy.ne.symm
    have hw_not_q' : w ∉ q'.support := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hqp |>.2
    let r : G.Walk u y := q'.takeUntil y hy_q'
    have hr_sub : ∀ z ∈ r.support, z ∈ q'.support := fun z hz => SimpleGraph.Walk.support_takeUntil_subset_support _ _ hz
    let hfull : G.Walk u w := r.concat hwy.symm
    have hav : ∀ e ∈ hfull.edges, e ≠ s(w, u) := by
      intro e he
      dsimp only [hfull] at he
      rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he
      rcases he with her | rfl
      · intro hwe; rw [hwe] at her
        exact hw_not_q' (hr_sub w (SimpleGraph.Walk.fst_mem_support_of_mem_edges r her))
      · intro hye; rw [Sym2.eq_iff] at hye
        rcases hye with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwy.ne h1.symm
        · exact hyu h1
    have hreach : (G.deleteEdges {s(w, u)}).Reachable u w :=
      ⟨hfull.toDeleteEdges {s(w, u)} (fun e he hm => hav e he (Set.mem_singleton_iff.mp hm))⟩
    exact ⟨w, u, hwS, hclosed w hwS u hwu, hwu, hreach⟩

/-- In a vertex-nodup walk ending at `x`, any edge incident to `x` must be the last edge. -/
private lemma nodup_walk_getLast_edge_of_mem_end {V : Type*} (G : SimpleGraph V) {x y : V} :
    ∀ {a b : V} (w : G.Walk a b), b = x → w.support.Nodup → s(x, y) ∈ w.edges →
      ∃ hne : w.edges ≠ [], w.edges.getLast hne = s(x, y) := by
  intro a b w; induction w with
  | nil => intro _ _ hm; simp at hm
  | @cons u₁ u₂ u_end h12 w' ih =>
    rintro rfl hnd hm
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hm
    cases w' with
    | nil =>
      refine ⟨by simp, ?_⟩
      simp only [SimpleGraph.Walk.edges_nil, List.mem_nil_iff, or_false] at hm
      exact hm.symm
    | @cons _ u₃ _ h23 w'' =>
      have hne_head : s(u_end, y) ≠ s(u₁, u₂) := by
        intro heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hnd.1 (SimpleGraph.Walk.end_mem_support _)
        · rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (SimpleGraph.Walk.end_mem_support w'')
      obtain ⟨hne, hlast⟩ := ih rfl hnd.2 (hm.resolve_left hne_head)
      exact ⟨by simp, by
        change (s(u₁, u₂) :: (SimpleGraph.Walk.cons h23 w'').edges).getLast _ = s(u_end, y)
        rw [List.getLast_cons hne]; exact hlast⟩

/-- Removing an edge `s(x, y)` from a cycle yields a simple path from `y` to `x`. -/
private lemma cycle_extract_path {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v x y : V}
    (p : G.Walk v v) (hp : p.IsCycle) (he_mem : s(x, y) ∈ p.edges) :
    ∃ q : G.Walk y x, q.IsPath ∧ s(x, y) ∉ q.edges ∧ q.length + 1 = p.length := by
  have hxy_supp : x ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he_mem
  let r : G.Walk x x := p.rotate x hxy_supp
  have hr_cyc : r.IsCycle := hp.rotate hxy_supp
  have hr_perm : r.edges.Perm p.edges := by
    dsimp only [r, SimpleGraph.Walk.rotate]
    rw [SimpleGraph.Walk.edges_append]
    refine List.perm_append_comm.trans ?_
    rw [← SimpleGraph.Walk.edges_append, SimpleGraph.Walk.take_spec]
  have hr_mem : s(x, y) ∈ r.edges := hr_perm.mem_iff.mpr he_mem
  cases hr_eq : r with
  | nil => rw [hr_eq] at hr_cyc; exact absurd rfl hr_cyc.ne_nil
  | @cons _ z _ hxz t =>
    rw [hr_eq] at hr_cyc hr_mem hr_perm
    have hrl : (SimpleGraph.Walk.cons hxz t).length = p.length := by
      have := hr_perm.length_eq; simpa [SimpleGraph.Walk.length_edges] using this
    by_cases hzy : z = y
    · subst hzy
      refine ⟨t, SimpleGraph.Walk.IsPath.mk' hr_cyc.support_nodup, ?_, by simp at hrl; omega⟩
      have hnd := hr_cyc.edges_nodup; simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    · rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hr_mem
      have ht_mem : s(x, y) ∈ t.edges := hr_mem.resolve_left fun heq => by
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hzy h2.symm
        · exact hxz.ne h1
      obtain ⟨ht_ne, ht_last⟩ := nodup_walk_getLast_edge_of_mem_end G t rfl hr_cyc.support_nodup ht_mem
      have hrev_cyc : (SimpleGraph.Walk.cons hxz t).reverse.IsCycle := hr_cyc.reverse
      have hrev_l : (SimpleGraph.Walk.cons hxz t).reverse.length = p.length := by
        rw [SimpleGraph.Walk.length_reverse]; exact hrl
      cases hrv : (SimpleGraph.Walk.cons hxz t).reverse with
      | nil => rw [hrv] at hrev_cyc; exact absurd rfl hrev_cyc.ne_nil
      | @cons _ z' _ hxz' t' =>
        rw [hrv] at hrev_cyc hrev_l
        have hedges : s(x, z') :: t'.edges = t.edges.reverse ++ [s(z, x)] := by
          have := congrArg SimpleGraph.Walk.edges hrv
          simpa [SimpleGraph.Walk.edges_reverse] using this.symm
        have hhead : s(x, z') = s(x, y) := by
          have h1 := List.getLast_eq_head_reverse (l := t.edges) ht_ne
          cases htr : t.edges.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp htr) ht_ne
          | cons hd tl =>
            rw [htr, List.cons_append, List.cons.injEq] at hedges
            simp only [htr, List.head_cons] at h1
            exact hedges.1.trans (h1.symm.trans ht_last)
        have hz'y : z' = y := by
          rw [Sym2.eq_iff] at hhead
          rcases hhead with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · exact absurd h2.symm hxz'.ne
        subst hz'y
        refine ⟨t', SimpleGraph.Walk.IsPath.mk' hrev_cyc.support_nodup, ?_, by simp at hrev_l; omega⟩
        have hnd := hrev_cyc.edges_nodup; simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1

/-- Subgraph consisting solely of layer-pair `0` slot edges. -/
private def pair0Graph {r d : ℕ} (hd : 1 ≤ d) {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) : SimpleGraph (SlotVert sz) where
  Adj x y := ∃ p : Fin (sz (⟨0, hd⟩ : Fin d).succ) × Fin r, slotJoins par ⟨⟨0, hd⟩, p⟩ x y
  symm := ⟨fun _ _ ⟨p, hp⟩ => ⟨p, hp.symm⟩⟩
  loopless := ⟨fun _ ⟨_, hp⟩ => slotJoins_ne hp rfl⟩

/-- Every vertex reaches layer `0` in `slotSimple par`. -/
private lemma slotSimple_reachable_layer0 {r d : ℕ} (hr : 2 ≤ r) {sz : Fin (d + 1) → ℕ}
    (par : SlotAssign r sz) (v : SlotVert sz) :
    ∃ u : Fin (sz 0), (slotSimple par).Reachable ⟨0, u⟩ v := by
  cases v with | mk iv uv =>
  have go : ∀ m (hm : m < d + 1) (w : Fin (sz ⟨m, hm⟩)),
      ∃ u : Fin (sz 0), (slotSimple par).Reachable ⟨0, u⟩ ⟨⟨m, hm⟩, w⟩ := by
    intro m; induction m with
    | zero => intro _ w; exact ⟨w, .refl _⟩
    | succ k ihk =>
      intro hm w
      obtain ⟨u, hu⟩ := ihk (by omega) (par ⟨k, by omega⟩ w ⟨0, by omega⟩)
      exact ⟨u, hu.trans (SimpleGraph.Adj.reachable (G := slotSimple par)
        ⟨⟨⟨k, by omega⟩, w, ⟨0, by omega⟩⟩, Or.inl ⟨rfl, rfl⟩⟩)⟩
  exact go iv.val iv.isLt uv

/-- Every vertex in layers `0` or `1` has degree at least `2` in `pair0Graph`. -/
private lemma pair0Graph_deg_ge_two {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    {sz : Fin (d + 1) → ℕ} (par : SlotAssign r sz) (hnp : NoParallel par)
    (hup0 : ∀ u : Fin (sz 0), r ≤ upDeg par ⟨0, hd⟩ u)
    (x : SlotVert sz) (hx : x.1 = (⟨0, hd⟩ : Fin d).castSucc ∨ x.1 = (⟨0, hd⟩ : Fin d).succ) :
    2 ≤ (open Classical in ((pair0Graph hd par).neighborFinset x).card) := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  rcases x with ⟨ix, ux⟩
  dsimp only at hx
  rcases hx with rfl | rfl
  · refine le_trans hr (le_trans (hup0 ux) ?_)
    apply Finset.card_le_card_of_injOn
      (fun p : Fin (sz i0.succ) × Fin r => (⟨i0.succ, p.1⟩ : SlotVert sz))
    · intro p hp
      have hpu : par i0 p.1 p.2 = ux := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      exact ⟨p, Or.inl ⟨by dsimp only [edgePar]; rw [hpu], rfl⟩⟩
    · intro ⟨j₁, t₁⟩ a1 ⟨j₂, t₂⟩ a2 heq
      have hj : j₁ = j₂ := Fin.ext (congrArg (fun z : SlotVert sz => z.2.val) heq)
      subst hj
      exact Prod.ext rfl
        (hnp i0 j₁ ((Finset.mem_filter.mp a1).2.trans (Finset.mem_filter.mp a2).2.symm))
  · refine le_trans hr (le_trans (by simp : r = (Finset.univ : Finset (Fin r)).card).le ?_)
    apply Finset.card_le_card_of_injOn
      (fun t : Fin r => (⟨i0.castSucc, par i0 ux t⟩ : SlotVert sz))
    · intro t _
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      exact ⟨(ux, t), Or.inr ⟨rfl, rfl⟩⟩
    · intro t₁ _ t₂ _ heq
      exact hnp i0 ux (Fin.ext (congrArg (fun z : SlotVert sz => z.2.val) heq))

/-- Helper: every connected component of `slotSimple par` contains a non-bridge edge in layer pair 0. -/
private lemma merge_find_nonbridge {r d : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    {sz : Fin (d + 1) → ℕ} (par : SlotAssign r sz) (hnp : NoParallel par)
    (hup0 : ∀ u : Fin (sz 0), r ≤ upDeg par ⟨0, hd⟩ u)
    (C : (slotSimple par).ConnectedComponent) :
    let i0 : Fin d := ⟨0, hd⟩
    let H := slotSimple par
    ∃ e : Fin (sz i0.succ) × Fin r,
      H.connectedComponentMk (edgePar par ⟨i0, e⟩) = C ∧
      H.connectedComponentMk (edgeCh ⟨i0, e⟩) = C ∧
      (H.deleteEdges {s(edgePar par ⟨i0, e⟩, edgeCh ⟨i0, e⟩)}).Reachable
        (edgePar par ⟨i0, e⟩) (edgeCh ⟨i0, e⟩) := by
  intro i0 H
  obtain ⟨v₀, hv₀⟩ := Quot.exists_rep C
  obtain ⟨u₀, hu₀⟩ := slotSimple_reachable_layer0 hr par v₀
  have hC0 : H.connectedComponentMk ⟨0, u₀⟩ = C :=
    (SimpleGraph.ConnectedComponent.eq.mpr hu₀).trans hv₀
  let S : Set (SlotVert sz) :=
    { x | H.connectedComponentMk x = C ∧ (x.1 = i0.castSucc ∨ x.1 = i0.succ) }
  have hS_closed : ∀ x ∈ S, ∀ y, (pair0Graph hd par).Adj x y → y ∈ S := by
    rintro x ⟨hxC, _⟩ y ⟨p, hp⟩
    refine ⟨(SimpleGraph.ConnectedComponent.eq.mpr
      (SimpleGraph.Adj.reachable (G := H) ⟨⟨i0, p⟩, hp⟩)).symm.trans hxC, ?_⟩
    rcases hp with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨x, y, hxS, hyS, ⟨p, hp⟩, hreach0⟩ :=
    exists_nonbridge_edge (pair0Graph hd par) S ⟨hC0, Or.inl rfl⟩ hS_closed
      (fun x hx => pair0Graph_deg_ge_two hr hd par hnp hup0 x hx.2)
  have hsubG : (pair0Graph hd par).deleteEdges {s(x, y)} ≤
      H.deleteEdges {s(edgePar par ⟨i0, p⟩, edgeCh ⟨i0, p⟩)} := by
    intro u v huv
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huv ⊢
    obtain ⟨⟨q, hq⟩, hne⟩ := huv
    refine ⟨⟨⟨i0, q⟩, hq⟩, fun hm => hne ?_⟩
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm
    · exact hm.trans Sym2.eq_swap
  obtain ⟨wk⟩ := hreach0
  have hwk : (H.deleteEdges {s(edgePar par ⟨i0, p⟩, edgeCh ⟨i0, p⟩)}).Reachable y x := ⟨wk.mapLe hsubG⟩
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨p, hxS.1, hyS.1, hwk.symm⟩
  · exact ⟨p, hyS.1, hxS.1, hwk⟩

/-- Component-merging switches in layer pair 0 preserving `NoParallel`, `GirthAtLeast`, and `upDeg`. -/
private lemma merge_components {r d g : ℕ} (hr : 2 ≤ r) (hd : 1 ≤ d)
    {sz : Fin (d + 1) → ℕ} (hsz_pos : ∀ i, 1 ≤ sz i)
    (par₁ : SlotAssign r sz)
    (hnp : NoParallel par₁) (hgirth : GirthAtLeast (slotSimple par₁) g)
    (hup0 : ∀ u : Fin (sz 0), r ≤ upDeg par₁ ⟨0, hd⟩ u) :
    ∃ par : SlotAssign r sz,
      (∀ (i : Fin d) (u : Fin (sz i.castSucc)), upDeg par i u = upDeg par₁ i u) ∧
      NoParallel par ∧ GirthAtLeast (slotSimple par) g ∧
      (slotSimple par).Connected ∧
      (diffEdges par₁ par).card ≤ 2 * sz 0 := by
  classical
  let compCard (par : SlotAssign r sz) : ℕ :=
    (Finset.univ.image (slotSimple par).connectedComponentMk).card
  have hcomp_le : ∀ par : SlotAssign r sz, compCard par ≤ sz 0 := by
    intro par
    let f : Fin (sz 0) → (slotSimple par).ConnectedComponent :=
      fun u => (slotSimple par).connectedComponentMk ⟨0, u⟩
    have hsub : Finset.univ.image (slotSimple par).connectedComponentMk ⊆ Finset.univ.image f := by
      intro C hC; obtain ⟨⟨iv, uv⟩, _, rfl⟩ := Finset.mem_image.mp hC
      suffices ∀ (m : ℕ) (hm : m < d + 1) (w : Fin (sz ⟨m, hm⟩)),
          ∃ u : Fin (sz 0), (slotSimple par).Reachable ⟨0, u⟩ ⟨⟨m, hm⟩, w⟩ by
        obtain ⟨u, hu⟩ := this iv.val iv.isLt uv
        exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, SimpleGraph.ConnectedComponent.eq.mpr hu⟩
      intro m; induction m with
      | zero => intro _ w; exact ⟨w, .refl _⟩
      | succ k ih =>
        intro hm w
        let p := par ⟨k, by omega⟩ w ⟨0, by omega⟩
        obtain ⟨u, hu⟩ := ih (by omega) p
        have hadj : (slotSimple par).Adj ⟨⟨k, by omega⟩, p⟩ ⟨⟨k + 1, hm⟩, w⟩ :=
          ⟨⟨⟨k, by omega⟩, w, ⟨0, by omega⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
        exact ⟨u, hu.trans hadj.reachable⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  suffices ∀ (nc : ℕ) (par : SlotAssign r sz),
      compCard par = nc →
      NoParallel par → GirthAtLeast (slotSimple par) g →
      (∀ u : Fin (sz 0), r ≤ upDeg par ⟨0, hd⟩ u) →
      ∃ par' : SlotAssign r sz,
        (∀ i u, upDeg par' i u = upDeg par i u) ∧
        NoParallel par' ∧ GirthAtLeast (slotSimple par') g ∧
        (slotSimple par').Connected ∧
        (diffEdges par par').card ≤ 2 * nc by
    obtain ⟨par', h1, h2, h3, h4, h5⟩ := this _ par₁ rfl hnp hgirth hup0
    exact ⟨par', h1, h2, h3, h4, h5.trans (Nat.mul_le_mul_left 2 (hcomp_le par₁))⟩
  intro nc; induction nc using Nat.strong_induction_on with
  | h nc ih =>
    intro par hnc hnp hgi hup0
    let H := slotSimple par
    have hneV : Nonempty (SlotVert sz) := ⟨⟨0, ⟨0, hsz_pos 0⟩⟩⟩
    by_cases hle1 : nc ≤ 1
    · refine ⟨par, fun _ _ => rfl, hnp, hgi, ⟨fun v w => ?_⟩, by simp [diffEdges]⟩
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact Finset.card_le_one.mp (show (Finset.univ.image H.connectedComponentMk).card ≤ 1 by
          change compCard par ≤ 1; omega)
        _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
        _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
    -- Pick two distinct components `C₁ ≠ C₂`.
    obtain ⟨C₁, hC₁m, C₂, hC₂m, hCne⟩ :=
      Finset.one_lt_card.mp (show 1 < (Finset.univ.image H.connectedComponentMk).card by
        change 1 < compCard par; omega)
    let i0 : Fin d := ⟨0, hd⟩
    obtain ⟨e₁, ha₁, hb₁, hr₁⟩ := merge_find_nonbridge hr hd par hnp hup0 C₁
    obtain ⟨e₂, ha₂, hb₂, hr₂⟩ := merge_find_nonbridge hr hd par hnp hup0 C₂
    set a₁ := edgePar par ⟨i0, e₁⟩; set b₁ := edgeCh ⟨i0, e₁⟩
    set a₂ := edgePar par ⟨i0, e₂⟩; set b₂ := edgeCh ⟨i0, e₂⟩
    have hdisj_C : ∀ x y, H.connectedComponentMk x = C₁ → H.connectedComponentMk y = C₂ → x ≠ y :=
      fun x y hx hy h => hCne (hx.symm.trans ((congrArg _ h).trans hy))
    have he12 : e₁ ≠ e₂ := fun h => hdisj_C a₁ a₂ ha₁ ha₂ (by simp [a₁, a₂, h])
    have hj12 : e₁.1 ≠ e₂.1 := fun h => hdisj_C b₁ b₂ hb₁ hb₂ (by simp [b₁, b₂, edgeCh, h])
    let par' := switchAssign par i0 e₁ e₂
    let H' := slotSimple par'
    -- `NoParallel par'`.
    have hnp' : NoParallel par' := by
      intro i' j t₁ t₂ heq
      by_cases hi : i' = i0
      · subst hi
        by_contra hne
        have heq_p : edgePar par' ⟨i0, j, t₁⟩ = edgePar par' ⟨i0, j, t₂⟩ := by simp [edgePar, heq]
        by_cases c1 : (j, t₁) = e₁
        · have c2 : (j, t₂) ≠ e₁ := fun h => hne (congrArg Prod.snd (c1.trans h.symm))
          have c2' : (j, t₂) ≠ e₂ := fun h => hj12 (by rw [← c1, ← h])
          rw [show (⟨i0, j, t₁⟩ : SlotEdge r sz) = ⟨i0, e₁⟩ by rw [c1], switchAssign_e1,
            switchAssign_eq_of_ne par i0 e₁ e₂ _ (by intro h; apply c2; simpa using h)
              (by intro h; apply c2'; simpa using h)] at heq_p
          have hc1 : H.connectedComponentMk (edgePar par ⟨i0, j, t₂⟩) = C₁ := by
            have := SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G := H)
              ⟨⟨i0, j, t₂⟩, Or.inl ⟨rfl, rfl⟩⟩)
            rw [this]; show (slotSimple par).connectedComponentMk ⟨i0.succ, j⟩ = C₁
            rw [show j = e₁.1 from congrArg Prod.fst c1]; exact hb₁
          exact hdisj_C _ a₂ hc1 ha₂ heq_p.symm
        · by_cases c1' : (j, t₁) = e₂
          · have c2 : (j, t₂) ≠ e₁ := fun h => hj12 (by rw [← h, ← c1'])
            have c2' : (j, t₂) ≠ e₂ := fun h => hne (congrArg Prod.snd (c1'.trans h.symm))
            rw [show (⟨i0, j, t₁⟩ : SlotEdge r sz) = ⟨i0, e₂⟩ by rw [c1'], switchAssign_e2,
              switchAssign_eq_of_ne par i0 e₁ e₂ _ (by intro h; apply c2; simpa using h)
                (by intro h; apply c2'; simpa using h)] at heq_p
            have hc2 : H.connectedComponentMk (edgePar par ⟨i0, j, t₂⟩) = C₂ := by
              have := SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G := H)
                ⟨⟨i0, j, t₂⟩, Or.inl ⟨rfl, rfl⟩⟩)
              rw [this]; show (slotSimple par).connectedComponentMk ⟨i0.succ, j⟩ = C₂
              rw [show j = e₂.1 from congrArg Prod.fst c1']; exact hb₂
            exact hdisj_C a₁ _ ha₁ hc2 heq_p
          · by_cases c2 : (j, t₂) = e₁
            · rw [show (⟨i0, j, t₂⟩ : SlotEdge r sz) = ⟨i0, e₁⟩ by rw [c2], switchAssign_e1,
                switchAssign_eq_of_ne par i0 e₁ e₂ _ (by intro h; apply c1; simpa using h)
                  (by intro h; apply c1'; simpa using h)] at heq_p
              have hc1 : H.connectedComponentMk (edgePar par ⟨i0, j, t₁⟩) = C₁ := by
                have := SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G := H)
                  ⟨⟨i0, j, t₁⟩, Or.inl ⟨rfl, rfl⟩⟩)
                rw [this]; show (slotSimple par).connectedComponentMk ⟨i0.succ, j⟩ = C₁
                rw [show j = e₁.1 from congrArg Prod.fst c2]; exact hb₁
              exact hdisj_C _ a₂ hc1 ha₂ heq_p
            · by_cases c2' : (j, t₂) = e₂
              · rw [show (⟨i0, j, t₂⟩ : SlotEdge r sz) = ⟨i0, e₂⟩ by rw [c2'], switchAssign_e2,
                  switchAssign_eq_of_ne par i0 e₁ e₂ _ (by intro h; apply c1; simpa using h)
                    (by intro h; apply c1'; simpa using h)] at heq_p
                have hc2 : H.connectedComponentMk (edgePar par ⟨i0, j, t₁⟩) = C₂ := by
                  have := SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable (G := H)
                    ⟨⟨i0, j, t₁⟩, Or.inl ⟨rfl, rfl⟩⟩)
                  rw [this]; show (slotSimple par).connectedComponentMk ⟨i0.succ, j⟩ = C₂
                  rw [show j = e₂.1 from congrArg Prod.fst c2']; exact hb₂
                exact hdisj_C a₁ _ ha₁ hc2 heq_p.symm
              · rw [switchAssign_eq_of_ne par i0 e₁ e₂ _ (by intro h; apply c1; simpa using h)
                    (by intro h; apply c1'; simpa using h),
                  switchAssign_eq_of_ne par i0 e₁ e₂ _ (by intro h; apply c2; simpa using h)
                    (by intro h; apply c2'; simpa using h)] at heq_p
                exact hne (hnp i0 j (Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) heq_p)))
      · simp [par', switchAssign, hi] at heq; exact hnp i' j heq
    -- Edge characterization of `H'`.
    have hnot_old : ¬ H'.Adj a₁ b₁ ∧ ¬ H'.Adj a₂ b₂ := by
      constructor
      · rintro ⟨⟨i', j, t⟩, ⟨hp, hc⟩ | ⟨hp, hc⟩⟩
        · have hi : i' = i0 := Fin.ext (by have := congrArg (fun x : SlotVert sz => x.1.val) hc; simp [edgeCh, b₁] at this; omega)
          subst hi; have hj : j = e₁.1 := Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) hc)
          subst hj
          have hpar_eq : edgePar par' ⟨i0, e₁.1, t⟩ = a₁ := hp
          by_cases ct : (e₁.1, t) = e₁
          · rw [show (⟨i0, e₁.1, t⟩ : SlotEdge r sz) = ⟨i0, e₁⟩ by rw [ct], switchAssign_e1] at hpar_eq
            exact hdisj_C a₁ a₂ ha₁ ha₂ hpar_eq.symm
          · have ct2 : (e₁.1, t) ≠ e₂ := fun h => hj12 (by rw [← h])
            rw [switchAssign_eq_of_ne par i0 e₁ e₂ _ (by intro h; apply ct; simpa using h)
              (by intro h; apply ct2; simpa using h)] at hpar_eq
            exact ct (Prod.ext rfl (hnp i0 e₁.1 (Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) hpar_eq))))
        · have := congrArg (fun x : SlotVert sz => x.1.val) hc; simp [edgeCh, a₁, edgePar] at this
      · rintro ⟨⟨i', j, t⟩, ⟨hp, hc⟩ | ⟨hp, hc⟩⟩
        · have hi : i' = i0 := Fin.ext (by have := congrArg (fun x : SlotVert sz => x.1.val) hc; simp [edgeCh, b₂] at this; omega)
          subst hi; have hj : j = e₂.1 := Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) hc)
          subst hj
          have hpar_eq : edgePar par' ⟨i0, e₂.1, t⟩ = a₂ := hp
          by_cases ct : (e₂.1, t) = e₂
          · rw [show (⟨i0, e₂.1, t⟩ : SlotEdge r sz) = ⟨i0, e₂⟩ by rw [ct], switchAssign_e2] at hpar_eq
            exact hdisj_C a₁ a₂ ha₁ ha₂ hpar_eq
          · have ct1 : (e₂.1, t) ≠ e₁ := fun h => hj12 (by rw [← h])
            rw [switchAssign_eq_of_ne par i0 e₁ e₂ _ (by intro h; apply ct1; simpa using h)
              (by intro h; apply ct; simpa using h)] at hpar_eq
            exact ct (Prod.ext rfl (hnp i0 e₂.1 (Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) hpar_eq))))
        · have := congrArg (fun x : SlotVert sz => x.1.val) hc; simp [edgeCh, a₂, edgePar] at this
    have hH'_adj : ∀ u v, H'.Adj u v →
        H.Adj u v ∨ s(u, v) = s(a₂, b₁) ∨ s(u, v) = s(a₁, b₂) := by
      rintro u v ⟨e, he⟩
      by_cases h1 : e = ⟨i0, e₁⟩
      · subst h1; right; left
        rw [slotJoins, switchAssign_e1] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap, a₂, b₁]
      · by_cases h2 : e = ⟨i0, e₂⟩
        · subst h2; right; right
          rw [slotJoins, switchAssign_e2] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap, a₁, b₂]
        · left; exact ⟨e, by rwa [slotJoins, switchAssign_eq_of_ne par i0 e₁ e₂ e h1 h2] at he⟩
    have hH_del_le : H.deleteEdges {s(a₁, b₁), s(a₂, b₂)} ≤ H' := by
      intro u v huv
      rw [SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at huv
      obtain ⟨⟨e, he⟩, hnd1, hnd2⟩ := huv
      refine ⟨e, ?_⟩
      have hne1 : e ≠ ⟨i0, e₁⟩ := by
        rintro rfl; apply hnd1
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap, a₁, b₁]
      have hne2 : e ≠ ⟨i0, e₂⟩ := by
        rintro rfl; apply hnd2
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap, a₂, b₂]
      rwa [slotJoins, switchAssign_eq_of_ne par i0 e₁ e₂ e hne1 hne2]
    have hnew1 : H'.Adj a₂ b₁ := ⟨⟨i0, e₁⟩, Or.inl ⟨switchAssign_e1 _ _ _ _, rfl⟩⟩
    have hnew2 : H'.Adj a₁ b₂ := ⟨⟨i0, e₂⟩, Or.inl ⟨switchAssign_e2 _ _ _ _, rfl⟩⟩
    -- Helper: any walk in `H.deleteEdges {e_del}` staying in one component lifts to `H'` if `e_other` is in another component.
    have hlift_del : ∀ (u v : SlotVert sz) (e_del : Sym2 (SlotVert sz)) (C : H.ConnectedComponent),
        (∀ x y : SlotVert sz, H.Adj x y → s(x, y) ≠ e_del → H.connectedComponentMk x = C → H'.Adj x y) →
        H.connectedComponentMk u = C →
        ∀ wk : (H.deleteEdges {e_del}).Walk u v, H'.Reachable u v := by
      intro u v e_del C hstep hu wk
      induction wk with
      | nil => exact .refl _
      | @cons x y z hxy q ihq =>
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
        have hadj' : H'.Adj x y := hstep x y hxy.1 hxy.2 hu
        have hy : H.connectedComponentMk y = C :=
          (SimpleGraph.ConnectedComponent.eq.mpr hxy.1.reachable).symm.trans hu
        exact hadj'.reachable.trans (ihq hy)
    -- Every `H`-reachable pair stays `H'`-reachable, and `a₂, b₁` merge `C₁, C₂`.
    have hadj_reach : ∀ u v, H.Adj u v → H'.Reachable u v := by
      intro u v huv
      by_cases h1 : s(u, v) = s(a₁, b₁)
      · obtain ⟨wk⟩ := hr₁
        have hwk : H'.Reachable a₁ b₁ := hlift_del a₁ b₁ s(a₁, b₁) C₁ (by
          intro x y hxy hne hx; apply hH_del_le
          rw [SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨hxy, hne, fun h => ?_⟩
          rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hdisj_C _ _ hx ha₂ rfl
          · exact hdisj_C _ _ hx hb₂ rfl) ha₁ wk
        rw [Sym2.eq_iff] at h1; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hwk; exact hwk.symm]
      · by_cases h2 : s(u, v) = s(a₂, b₂)
        · obtain ⟨wk⟩ := hr₂
          have hwk : H'.Reachable a₂ b₂ := hlift_del a₂ b₂ s(a₂, b₂) C₂ (by
            intro x y hxy hne hx; apply hH_del_le
            rw [SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            refine ⟨hxy, fun h => ?_, hne⟩
            rw [Sym2.eq_iff] at h
            rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hdisj_C _ _ ha₁ hx rfl
            · exact hdisj_C _ _ hb₁ hx rfl) ha₂ wk
          rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hwk; exact hwk.symm]
        · exact (hH_del_le (by
            rw [SimpleGraph.deleteEdges_adj, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨huv, h1, h2⟩)).reachable
    have hreach_mono : ∀ u v, H.Reachable u v → H'.Reachable u v := by
      rintro u v ⟨wk⟩; induction wk with
      | nil => exact .refl _
      | cons h _ ihw => exact (hadj_reach _ _ h).trans ihw
    -- Helper: crossing `C₂` along a path avoids the two cross edges and yields a cycle in `H`.
    have hcross_len : ∀ (x y x' y' : SlotVert sz),
        H.connectedComponentMk x = C₁ → H.connectedComponentMk x' = C₁ →
        H.connectedComponentMk y = C₂ → H.connectedComponentMk y' = C₂ →
        (s(a₂, b₁) = s(x, y) ∧ s(a₁, b₂) = s(x', y') ∨
          s(a₂, b₁) = s(x', y') ∧ s(a₁, b₂) = s(x, y)) →
        H.Adj y' y → ¬ H'.Adj y y' →
        ∀ (v : SlotVert sz) (p : H'.Walk v v), p.IsCycle → s(x, y) ∈ p.edges → g ≤ p.length := by
      intro x y x' y' hxC hx'C hyC hy'C hpair_eq hHy'y hnH' v p hp he_mem
      obtain ⟨q, hqp, hq_av, hql⟩ := cycle_extract_path p hp he_mem
      -- Find prefix of `q` staying in `C₂` until `y'`.
      have hexit : ∀ (u w : SlotVert sz) (qw : H'.Walk u w),
          qw.IsPath → s(x, y) ∉ qw.edges →
          H.connectedComponentMk u = C₂ → H.connectedComponentMk w = C₁ →
          ∃ q₁ : H'.Walk u y', q₁.IsPath ∧ q₁.length < qw.length ∧
            (∀ e ∈ q₁.edges, ∀ a b, e = s(a, b) → H.Adj a b) ∧
            (∀ z ∈ q₁.support, z ∈ qw.support) := by
        intro u w qw; induction qw with
        | nil => intro _ _ hu hw; exact absurd (hu.symm.trans hw) hCne.symm
        | @cons u₁ u₂ _ h12 qw' ihw =>
          intro hqwp hav hu₁ hw
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hav
          rcases hH'_adj u₁ u₂ h12 with hH12 | hc1 | hc2
          · have hu₂ : H.connectedComponentMk u₂ = C₂ :=
              (SimpleGraph.ConnectedComponent.eq.mpr hH12.reachable).symm.trans hu₁
            obtain ⟨q₁, hq1p, hq1l, hq1e, hq1s⟩ := ihw ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hqwp).1
              hav.2 hu₂ hw
            exact ⟨.cons h12 q₁,
              SimpleGraph.Walk.IsPath.cons hq1p (fun hm => ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hqwp).2 (hq1s u₁ hm)),
              by simp; omega,
              fun e he a b hab => by
                rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
                rcases he with rfl | he'
                · rw [Sym2.eq_iff] at hab; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hH12
                  · exact hH12.symm
                · exact hq1e e he' a b hab,
              fun z hz => by
                rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
                exact hz.imp_right (hq1s z)⟩
          · have hpair' : s(u₁, u₂) = s(x', y') := by
              rcases hpair_eq with ⟨ha, _⟩ | ⟨ha, _⟩
              · exact absurd (hc1.trans ha).symm hav.1
              · exact hc1.trans ha
            rw [Sym2.eq_iff] at hpair'
            rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (hu₁.symm.trans hx'C) hCne.symm
            · exact ⟨.nil, .nil, by simp, by simp, fun z hz => by simp at hz ⊢; exact Or.inl hz⟩
          · have hpair' : s(u₁, u₂) = s(x', y') := by
              rcases hpair_eq with ⟨_, hb⟩ | ⟨_, hb⟩
              · exact hc2.trans hb
              · exact absurd (hc2.trans hb).symm hav.1
            rw [Sym2.eq_iff] at hpair'
            rcases hpair' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (hu₁.symm.trans hx'C) hCne.symm
            · exact ⟨.nil, .nil, by simp, by simp, fun z hz => by simp at hz ⊢; exact Or.inl hz⟩
      obtain ⟨q₁, hq1p, hq1l, hq1e, _⟩ := hexit y x q hqp hq_av hyC hxC
      let qH : H.Walk y y' := q₁.transfer H (fun e he => by
        induction e using Sym2.ind with | _ a b => exact hq1e s(a, b) he a b rfl)
      have hqHp : qH.IsPath := hq1p.transfer _
      have hne_e : s(y', y) ∉ qH.edges := by
        intro hm; rw [SimpleGraph.Walk.edges_transfer] at hm
        rw [Sym2.eq_swap] at hm
        exact hnH' (q₁.adj_of_mem_edges hm)
      have hcycH : (SimpleGraph.Walk.cons hHy'y qH).IsCycle :=
        { edges_nodup := by rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]; exact ⟨hne_e, hqHp.edges_nodup⟩
          ne_nil := by simp
          support_nodup := by simpa [SimpleGraph.Walk.support_cons] using hqHp.support_nodup }
      have hgl : g ≤ qH.length + 1 := hgi _ hcycH
      have hql_eq : qH.length = q₁.length := SimpleGraph.Walk.length_transfer q₁ _
      omega
    have hgirth' : GirthAtLeast H' g := by
      intro v p hp
      by_cases h1 : s(b₁, a₂) ∈ p.edges
      · exact hcross_len b₁ a₂ a₁ b₂ hb₁ ha₁ ha₂ hb₂
          (Or.inl ⟨Sym2.eq_swap, rfl⟩)
          ⟨⟨i0, e₂⟩, Or.inr ⟨rfl, rfl⟩⟩ hnot_old.2 v p hp h1
      · by_cases h2 : s(a₁, b₂) ∈ p.edges
        · exact hcross_len a₁ b₂ b₁ a₂ ha₁ hb₁ hb₂ ha₂
            (Or.inr ⟨Sym2.eq_swap, rfl⟩)
            ⟨⟨i0, e₂⟩, Or.inl ⟨rfl, rfl⟩⟩ (fun h => hnot_old.2 h.symm) v p hp h2
        · have hpH : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => by
            induction e using Sym2.ind with | _ a b =>
            rcases hH'_adj a b (p.adj_of_mem_edges he) with h | hc1 | hc2
            · exact h
            · rw [hc1, Sym2.eq_swap] at he; exact absurd he h1
            · rw [hc2] at he; exact absurd he h2
          exact le_trans (hgi _ (hp.transfer (H := H) hpH)) (SimpleGraph.Walk.length_transfer p hpH).le
    -- Component count strictly drops because `H.ConnectedComponent → H'.ConnectedComponent` is surjective and identifies `C₁, C₂`.
    have hcomp_lt : compCard par' < nc := by
      rw [← hnc]
      let f : H.ConnectedComponent → H'.ConnectedComponent :=
        Quot.lift (fun v => H'.connectedComponentMk v) (fun u v huv =>
          SimpleGraph.ConnectedComponent.eq.mpr (hreach_mono u v huv))
      have hcoll : f C₁ = f C₂ := by
        rw [← hb₁, ← ha₂]
        exact SimpleGraph.ConnectedComponent.eq.mpr hnew1.symm.reachable
      let imgH := Finset.univ.image H.connectedComponentMk
      have hsub : Finset.univ.image H'.connectedComponentMk ⊆ (imgH.erase C₂).image f := by
        intro C' hC'; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hC'
        have hv : H.connectedComponentMk v ∈ imgH := Finset.mem_image_of_mem _ (Finset.mem_univ v)
        by_cases hC : H.connectedComponentMk v = C₂
        · exact Finset.mem_image.mpr ⟨C₁, Finset.mem_erase.mpr ⟨hCne, hC₁m⟩, hcoll.trans (congrArg f hC.symm)⟩
        · exact Finset.mem_image.mpr ⟨H.connectedComponentMk v, Finset.mem_erase.mpr ⟨hC, hv⟩, rfl⟩
      calc
        compCard par' ≤ ((imgH.erase C₂).image f).card := Finset.card_le_card hsub
        _ ≤ (imgH.erase C₂).card := Finset.card_image_le
        _ < imgH.card := Finset.card_erase_lt_of_mem hC₂m
    obtain ⟨par_f, hf_up, hf_np, hf_gi, hf_conn, hf_diff⟩ :=
      ih _ hcomp_lt par' rfl hnp' hgirth' (fun u => le_trans (hup0 u) (upDeg_switch par i0 e₁ e₂ i0 u).ge)
    refine ⟨par_f, fun i' u => (hf_up i' u).trans (upDeg_switch par i0 e₁ e₂ i' u),
      hf_np, hf_gi, hf_conn, ?_⟩
    have htri : diffEdges par par_f ⊆ diffEdges par par' ∪ diffEdges par' par_f := by
      intro e he; simp only [diffEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
      by_cases h : par e.1 e.2.1 e.2.2 = par' e.1 e.2.1 e.2.2
      · exact Or.inr (h ▸ he)
      · exact Or.inl h
    have hd1 : (diffEdges par par').card ≤ 2 := by
      simpa [diffEdges] using diffEdges_switch_le par par i0 e₁ e₂
    have := (Finset.card_le_card htri).trans (Finset.card_union_le _ _)
    omega

/-- Graph invariants of `slotSimple par` when `par` has no parallel edges. -/
private lemma slotSimple_props {r l d : ℕ} (hd : 1 ≤ d)
    {sz : Fin (d + 1) → ℕ} (hsz_pos : ∀ i, 1 ≤ sz i)
    (par : SlotAssign r sz) (hnp : NoParallel par)
    (hup0 : ∀ u : Fin (sz 0), r ≤ upDeg par ⟨0, hd⟩ u)
    (hup_ub : ∀ (i : Fin d) (u : Fin (sz i.castSucc)), upDeg par i u ≤ r + l) :
    let H := slotSimple par
    IsBipartite H ∧ MinDegEq H r ∧ DegeneracyEq H r ∧ MaxDegLe H (2 * r + l) := by
  classical
  intro H
  have hbip : IsBipartite H := ⟨fun v => decide (v.1.val % 2 = 0), by
    rintro u v ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have a := congrArg (fun x : SlotVert sz => x.1.val) h1
      have b := congrArg (fun x : SlotVert sz => x.1.val) h2
      simp only [edgePar, edgeCh, Fin.val_castSucc, Fin.val_succ] at a b
      intro heq; simp only [decide_eq_decide] at heq; omega
    · have a := congrArg (fun x : SlotVert sz => x.1.val) h1
      have b := congrArg (fun x : SlotVert sz => x.1.val) h2
      simp only [edgePar, edgeCh, Fin.val_castSucc, Fin.val_succ] at a b
      intro heq; simp only [decide_eq_decide] at heq; omega⟩
  have hdeg_split : ∀ (iv : Fin (d + 1)) (uv : Fin (sz iv)),
      let up := (H.neighborFinset ⟨iv, uv⟩).filter fun w => iv.val < w.1.val
      let dn := (H.neighborFinset ⟨iv, uv⟩).filter fun w => w.1.val < iv.val
      (H.neighborSet ⟨iv, uv⟩).ncard = up.card + dn.card ∧
      (∀ (hi : iv.val < d), up.card = upDeg par ⟨iv.val, hi⟩ uv) ∧
      (¬ iv.val < d → up.card = 0) ∧
      (iv.val = 0 → dn.card = 0) ∧
      (1 ≤ iv.val → dn.card = r) := by
    intro iv uv up dn
    have hdisj : Disjoint up dn := by
      rw [Finset.disjoint_filter]; intro w _ h1 h2; omega
    have hunion : up ∪ dn = H.neighborFinset ⟨iv, uv⟩ := by
      ext w; simp only [up, dn, Finset.mem_union, Finset.mem_filter, ← and_or_left, and_iff_left_iff_imp]
      intro hw
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (SimpleGraph.mem_neighborFinset H _ _).mp hw
      · left; have a := congrArg (fun x : SlotVert sz => x.1.val) h1
        have b := congrArg (fun x : SlotVert sz => x.1.val) h2; simp [edgePar, edgeCh] at a b; omega
      · right; have a := congrArg (fun x : SlotVert sz => x.1.val) h1
        have b := congrArg (fun x : SlotVert sz => x.1.val) h2; simp [edgePar, edgeCh] at a b; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Set.ncard_eq_toFinset_card',
        show (H.neighborSet ⟨iv, uv⟩).toFinset = H.neighborFinset ⟨iv, uv⟩ by ext w; simp [SimpleGraph.mem_neighborFinset],
        ← hunion, Finset.card_union_of_disjoint hdisj]
    · intro hi
      let id' : Fin d := ⟨iv.val, hi⟩
      symm
      apply Finset.card_bij (fun p _ => (⟨id'.succ, p.1⟩ : SlotVert sz))
      · intro p hp
        refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr
          ⟨⟨id', p⟩, Or.inl ⟨Sigma.ext rfl (heq_of_eq (Finset.mem_filter.mp hp).2), rfl⟩⟩, by simp [id']⟩
      · intro ⟨j₁, t₁⟩ a1 ⟨j₂, t₂⟩ a2 heq
        have hj : j₁ = j₂ := Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) heq)
        subst hj
        exact Prod.ext rfl (hnp id' j₁ ((Finset.mem_filter.mp a1).2.trans (Finset.mem_filter.mp a2).2.symm))
      · intro ⟨iw, uw⟩ hw
        obtain ⟨hn, hlt⟩ := Finset.mem_filter.mp hw
        obtain ⟨⟨ie, je, te⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (SimpleGraph.mem_neighborFinset H _ _).mp hn
        · have hie : ie = id' := Fin.ext (congrArg (fun x : SlotVert sz => x.1.val) h1)
          subst hie
          have hiw : iw = id'.succ := Fin.ext (congrArg (fun x : SlotVert sz => x.1.val) h2).symm
          subst hiw
          refine ⟨(je, te), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) h1)⟩,
            Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) h2)))⟩
        · have a := congrArg (fun x : SlotVert sz => x.1.val) h1
          have b := congrArg (fun x : SlotVert sz => x.1.val) h2
          simp only [edgePar, edgeCh, Fin.val_castSucc, Fin.val_succ] at a b
          dsimp only at hlt; omega
    · intro hni
      rw [Finset.card_eq_zero]; ext w; simp only [up, Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro h; have := w.1.isLt; omega
    · intro h0
      rw [Finset.card_eq_zero]; ext w; simp only [dn, Finset.mem_filter, Finset.notMem_empty, iff_false]
      intro h; omega
    · intro h1
      let id' : Fin d := ⟨iv.val - 1, by omega⟩
      have hiv : iv = id'.succ := Fin.ext (by simp [id']; omega)
      let uv' : Fin (sz id'.succ) := uv.cast (congrArg sz hiv)
      refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin r)).card = r)
      symm
      apply Finset.card_bij (fun t _ => (⟨id'.castSucc, par id' uv' t⟩ : SlotVert sz))
      · intro t _
        refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr
          ⟨⟨id', uv', t⟩, Or.inr ⟨rfl, Sigma.ext hiv.symm (by
            dsimp only [edgeCh, uv']
            exact (show ∀ (b : Fin (d + 1)) (h : iv = b), uv.cast (congrArg sz h) ≍ uv from
              fun _ h => by subst h; rfl) id'.succ hiv)⟩⟩,
          by show id'.castSucc.val < iv.val; simp only [id', Fin.val_castSucc]; omega⟩
      · intro t₁ _ t₂ _ heq
        exact hnp id' uv' (Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) heq))
      · intro ⟨iw, uw⟩ hw
        obtain ⟨hn, hlt⟩ := Finset.mem_filter.mp hw
        obtain ⟨⟨ie, je, te⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := (SimpleGraph.mem_neighborFinset H _ _).mp hn
        · have a := congrArg (fun x : SlotVert sz => x.1.val) h1
          have b := congrArg (fun x : SlotVert sz => x.1.val) h2
          simp only [edgePar, edgeCh, Fin.val_castSucc, Fin.val_succ] at a b
          dsimp only at hlt; omega
        · have hie : ie = id' := Fin.ext (by
            have hv := congrArg (fun x : SlotVert sz => x.1.val) h2
            simp only [edgeCh, Fin.val_succ] at hv; dsimp only [id']; omega)
          subst hie
          have hje : je = uv' := Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) h2)
          subst hje
          have hiw : iw = id'.castSucc := Fin.ext (congrArg (fun x : SlotVert sz => x.1.val) h1).symm
          subst hiw
          exact ⟨te, Finset.mem_univ _,
            Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg (fun x : SlotVert sz => x.2.val) h1)))⟩
  have hmin_ge : MinDegGe H r := fun ⟨iv, uv⟩ => by
    obtain ⟨heq, hu_eq, _, _, hd_eq⟩ := hdeg_split iv uv
    rw [heq]
    by_cases h0 : iv.val = 0
    · obtain rfl : iv = 0 := Fin.ext h0
      rw [hu_eq hd]; exact Nat.le_add_right_of_le (hup0 uv)
    · rw [hd_eq (by omega)]; exact Nat.le_add_left _ _
  have hmin_eq : MinDegEq H r := ⟨hmin_ge, ⟨Fin.last d, ⟨0, hsz_pos _⟩⟩, by
    obtain ⟨heq, _, hu0, _, hd_eq⟩ := hdeg_split (Fin.last d) ⟨0, hsz_pos _⟩
    rw [heq, hu0 (by simp), hd_eq (by simp; omega), zero_add]⟩
  have hmax : MaxDegLe H (2 * r + l) := fun ⟨iv, uv⟩ => by
    obtain ⟨heq, hu_eq, hu0, hd0, hd_eq⟩ := hdeg_split iv uv
    rw [heq]
    have hu_le : ((H.neighborFinset ⟨iv, uv⟩).filter fun w => iv.val < w.1.val).card ≤ r + l := by
      by_cases hi : iv.val < d
      · rw [hu_eq hi]; exact hup_ub ⟨iv.val, hi⟩ uv
      · rw [hu0 hi]; omega
    have hd_le : ((H.neighborFinset ⟨iv, uv⟩).filter fun w => w.1.val < iv.val).card ≤ r := by
      by_cases h0 : iv.val = 0
      · rw [hd0 h0]; omega
      · rw [hd_eq (by omega)]
    omega
  have hdeg_r : IsDegenerate H r := fun S hSne => by
    obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S (fun w => w.1.val) hSne
    refine ⟨v, hvS, ?_⟩
    obtain ⟨_, _, _, hd0, hd_eq⟩ := hdeg_split v.1 v.2
    rw [Set.ncard_eq_toFinset_card']
    have hsub : (H.neighborSet v ∩ (S : Set (SlotVert sz))).toFinset ⊆
        (H.neighborFinset v).filter fun w => w.1.val < v.1.val := by
      intro w hw
      simp only [Set.mem_toFinset, Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Finset.mem_coe] at hw
      refine Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset H _ _).mpr hw.1, ?_⟩
      have hle := hvmax w hw.2
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hw.1
      · have a := congrArg (fun x : SlotVert sz => x.1.val) h1
        have b := congrArg (fun x : SlotVert sz => x.1.val) h2; simp [edgePar, edgeCh] at a b; omega
      · have a := congrArg (fun x : SlotVert sz => x.1.val) h1
        have b := congrArg (fun x : SlotVert sz => x.1.val) h2; simp [edgePar, edgeCh] at a b; omega
    refine (Finset.card_le_card hsub).trans ?_
    by_cases h0 : v.1.val = 0
    · rw [hd0 h0]; exact Nat.zero_le _
    · rw [hd_eq (by omega)]
  have hdeg_eq : DegeneracyEq H r := ⟨hdeg_r, fun r' hr' hbad => by
    obtain ⟨v, _, hv⟩ := hbad Finset.univ ⟨⟨0, ⟨0, hsz_pos 0⟩⟩, Finset.mem_univ _⟩
    simp only [Finset.coe_univ, Set.inter_univ] at hv
    have := hmin_ge v; omega⟩
  exact ⟨hbip, hmin_eq, hdeg_eq, hmax⟩

/-- Transfer graph invariants and extremal number along `V ≃ Fin N`. -/
private lemma iso_fin_transfer {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {r g Δ : ℕ}
    (hconn : H.Connected) (hbip : IsBipartite H) (hmin : MinDegEq H r)
    (hdeg : DegeneracyEq H r) (hgi : GirthAtLeast H g) (hmax : MaxDegLe H Δ) :
    ∃ (HN : SimpleGraph (Fin (Fintype.card V))),
      HN.Connected ∧ IsBipartite HN ∧ MinDegEq HN r ∧ DegeneracyEq HN r ∧
      GirthAtLeast HN g ∧ MaxDegLe HN Δ ∧
      ∀ n : ℕ, extremalNumber n H = extremalNumber n HN := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let HN : SimpleGraph (Fin (Fintype.card V)) := H.comap e.symm
  let iso : H ≃g HN := { toEquiv := e, map_rel_iff' := fun {u v} => by simp [HN] }
  have hneN : Nonempty (Fin (Fintype.card V)) := e.nonempty_congr.mp hconn.nonempty
  have hdeg_eq : ∀ x, (HN.neighborSet x).ncard = (H.neighborSet (e.symm x)).ncard := fun x => by
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    apply Finset.card_bij (fun y _ => e.symm y)
    · intro y hy; simpa [HN] using hy
    · intro _ _ _ _ h; exact e.symm.injective h
    · intro w hw; exact ⟨e w, by simpa [HN] using hw, e.symm_apply_apply w⟩
  refine ⟨HN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun x y => ?_⟩
    obtain ⟨wk⟩ := hconn.preconnected (e.symm x) (e.symm y)
    have hwk : HN.Reachable (iso (e.symm x)) (iso (e.symm y)) := ⟨wk.map iso.toHom⟩
    simpa [iso] using hwk
  · obtain ⟨col, hcol⟩ := hbip
    exact ⟨fun x => col (e.symm x), fun x y hxy => hcol _ _ hxy⟩
  · exact ⟨fun x => hdeg_eq x ▸ hmin.1 _, let ⟨v, hv⟩ := hmin.2; ⟨e v, by rw [hdeg_eq, e.symm_apply_apply, hv]⟩⟩
  · refine ⟨fun S hSne => ?_, fun r' hr' hbad => hdeg.2 r' hr' fun S hSne => ?_⟩
    · obtain ⟨v, hvS, hvle⟩ := hdeg.1 (S.image e.symm) (hSne.image _)
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hvS
      refine ⟨x, hxS, le_trans ?_ hvle⟩
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      apply Finset.card_le_card_of_injOn e.symm
      · intro y hy; simp only [Finset.mem_coe, Set.mem_toFinset, Set.mem_inter_iff,
          SimpleGraph.mem_neighborSet, Finset.mem_image, HN, SimpleGraph.comap_adj] at hy ⊢
        exact ⟨hy.1, y, hy.2, rfl⟩
      · intro _ _ _ _ h; exact e.symm.injective h
    · obtain ⟨x, hxS, hxle⟩ := hbad (S.image e) (hSne.image _)
      obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hxS
      refine ⟨v, hvS, le_trans ?_ hxle⟩
      rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
      apply Finset.card_le_card_of_injOn e
      · intro w hw; simp only [Finset.mem_coe, Set.mem_toFinset, Set.mem_inter_iff,
          SimpleGraph.mem_neighborSet, Finset.mem_image, HN, SimpleGraph.comap_adj] at hw ⊢
        exact ⟨by simpa using hw.1, w, hw.2, rfl⟩
      · intro _ _ _ _ h; exact e.injective h
  · intro x p hp
    have hcyc : (p.map iso.symm.toHom).IsCycle :=
      { edges_nodup := by rw [SimpleGraph.Walk.edges_map]; exact hp.edges_nodup.map (Sym2.map.injective iso.symm.injective)
        ne_nil := by intro h; apply hp.ne_nil; cases p with | nil => rfl | cons _ _ => simp at h
        support_nodup := by
          cases p with
          | nil => exact absurd rfl hp.ne_nil
          | cons _ q =>
            simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.support_cons, List.tail_cons,
              SimpleGraph.Walk.support_map]
            exact (by simpa using hp.support_nodup : q.support.Nodup).map iso.symm.injective }
    simpa [SimpleGraph.Walk.length_map] using hgi _ hcyc
  · intro x; exact hdeg_eq x ▸ hmax _
  · intro n; dsimp [extremalNumber]; congr 1; ext k
    constructor <;> rintro ⟨G, hfree, rfl⟩
    · exact ⟨G, ⟨fun φ => hfree.elim ⟨φ.toHom.comp iso.toHom, φ.injective.comp iso.injective⟩⟩, rfl⟩
    · exact ⟨G, ⟨fun φ => hfree.elim ⟨φ.toHom.comp iso.symm.toHom, φ.injective.comp iso.symm.injective⟩⟩, rfl⟩

/-- Helper: `slotSimple par` cannot embed into a Hamming host satisfying `(G4)`. -/
private lemma degree_no_hamming_copy {r l d L₀ m : ℕ} (hr : 2 ≤ r) (hrl : 1 ≤ r + l)
    (hL₀_pos : 1 ≤ L₀) (hm : 1 ≤ m) {h θ z a η Fstar lam : ℝ}
    (hh0 : 0 < h) (hh_hi : h ≤ 11 / 20) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hz1 : z < 1) (hF0 : 0 ≤ Fstar) (hlam0 : 0 < lam)
    (hhz_lt1 : h * z < 11 / 20) (hg3_gap : 7 * lam ≤ h * z - Fstar - a - η)
    (sz : Fin (d + 1) → ℕ) (hsz0 : sz 0 = L₀)
    (hsz_mul : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc)
    (π : SlotCfg r l d sz) (par : SlotAssign r sz)
    (hdiff_tot : (open Classical in (diffEdges (cfgToAssign hrl sz hsz_mul π) par).card) ≤ 7 * L₀)
    (hVwt_ge : 100 * (L₀ : ℝ) ≤ lam * ∑ i : Fin (d + 1), θ ^ i.val * (sz i : ℝ))
    (hlogZ_ub : Real.log (rootZ r l h θ hrl d sz hsz_mul π) ≤
      Fstar * ((∑ i : Fin (d + 1), θ ^ i.val * (sz i : ℝ)) - (L₀ : ℝ)) + 2 * (L₀ : ℝ))
    (SX SY : (Fin m → Bool) → Bool)
    (hg4 : ∀ (ℓ : ℕ), ℓ ≤ ∑ i : Fin (d + 1), sz i →
      ∀ v : Fin ℓ → ({ x : Fin m → Bool // SX x = true } ⊕ { y : Fin m → Bool // SY y = true }),
        Function.Injective v →
        (Real.log 2 - a - η) * (ℓ : ℝ) ≤
          shannonEntropy (empLaw (fun c (j : Fin ℓ) => Sum.elim Subtype.val Subtype.val (v j) c))) :
    IsHFree (slotSimple par) (hammingGraph z SX SY).toSimpleGraph := by
  classical
  refine ⟨fun φ => ?_⟩
  let H := slotSimple par
  let par₀ := cfgToAssign hrl sz hsz_mul π
  let Vwt : ℝ := ∑ i : Fin (d + 1), θ ^ i.val * (sz i : ℝ)
  have hlb := log_rootZ_ge_of_copy (by omega) hrl hm hh0.le hθ0.le hθ1 hz1.le
    sz hsz_mul π H SX SY hg4 φ
  dsimp only at hlb
  let cnt (i : Fin d) : ℕ :=
    (Finset.univ.filter fun p : Fin (sz i.succ) × Fin r =>
      ¬ H.Adj ⟨i.castSucc, slotParent r l (sz i.castSucc) (sz i.succ) (hsz_mul i) hrl (π i) p.1 p.2⟩
        ⟨i.succ, p.1⟩).card
  have hmiss_sum : ∑ i : Fin d, θ ^ (i.val + 1) * (cnt i : ℝ) ≤ (7 * L₀ : ℕ) := by
    calc
      ∑ i : Fin d, θ ^ (i.val + 1) * (cnt i : ℝ) ≤ ∑ i : Fin d, (cnt i : ℝ) :=
        Finset.sum_le_sum fun i _ =>
          (mul_le_mul_of_nonneg_right (pow_le_one₀ hθ0.le hθ1) (Nat.cast_nonneg _)).trans_eq (one_mul _)
      _ ≤ ((diffEdges par₀ par).card : ℝ) := by
        rw [← Nat.cast_sum]; norm_cast
        let badE : Finset (SlotEdge r sz) := Finset.univ.filter fun e =>
          ¬ H.Adj ⟨e.1.castSucc, par₀ e.1 e.2.1 e.2.2⟩ ⟨e.1.succ, e.2.1⟩
        have hsub : badE ⊆ diffEdges par₀ par := by
          intro e he
          simp only [badE, diffEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          intro heq; apply he; exact ⟨e, Or.inl ⟨by dsimp only [edgePar]; rw [heq], rfl⟩⟩
        refine le_trans ?_ (Finset.card_le_card hsub)
        rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.fst) (t := (Finset.univ : Finset (Fin d)))
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_le_sum; intro i _
        apply Finset.card_le_card_of_injOn (fun p : Fin (sz i.succ) × Fin r => (⟨i, p⟩ : SlotEdge r sz))
        · intro p hp; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
        · intro _ _ _ _ heq; simp only [Sigma.mk.inj_iff, true_and] at heq; exact eq_of_heq heq
      _ ≤ _ := by exact_mod_cast hdiff_tot
  have hrr : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrr]
  have h2hr : 2 * h / (r : ℝ) ≤ 1 := by rw [div_le_one hrr0]; linarith only [hh_hi, hrr]
  have hmiss_pen : (2 * h / (r : ℝ)) * ∑ i : Fin d, θ ^ (i.val + 1) * (cnt i : ℝ) ≤ 7 * (L₀ : ℝ) := by
    have hm1 := mul_le_mul h2hr hmiss_sum
      (Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hθ0.le _) (Nat.cast_nonneg _)) zero_le_one
    push_cast at hm1; linarith only [hm1]
  have hL₀_r : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
  have hVwt_pos : 0 < Vwt := pos_of_mul_pos_right (lt_of_lt_of_le (by linarith only [hL₀_r]) hVwt_ge) hlam0.le
  have hgap_V := mul_le_mul_of_nonneg_right hg3_gap hVwt_pos.le
  have hhzF := mul_le_mul_of_nonneg_right (show h * z - Fstar ≤ 1 by linarith only [hhz_lt1, hF0]) hL₀_r.le
  rw [hsz0] at hlb
  have hlb' : h * z * (Vwt - (L₀ : ℝ)) - (a + η) * Vwt -
      (2 * h / (r : ℝ)) * ∑ i : Fin d, θ ^ (i.val + 1) * (cnt i : ℝ) ≤
      Real.log (rootZ r l h θ hrl d sz hsz_mul π) := hlb
  have hdiff_id : (h * z * (Vwt - (L₀ : ℝ)) - (a + η) * Vwt - 7 * (L₀ : ℝ)) -
      (Fstar * (Vwt - (L₀ : ℝ)) + 2 * (L₀ : ℝ)) =
      (h * z - Fstar - a - η) * Vwt - (h * z - Fstar) * (L₀ : ℝ) - 9 * (L₀ : ℝ) := by ring
  linarith only [hlogZ_ub, hlb', hmiss_pen, hVwt_ge, hgap_V, hhzF, hL₀_r, hdiff_id]

/-- Unified core theorem for Section 4 (`theorem_degree`). -/
theorem theorem_degree_core (c τ δ : ℝ)
    (hc0 : 0 < c) (hc1 : c ≤ 1 / 8)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10 ^ 6)
    (r₀ : ℕ) (hr₀ : 2 ≤ r₀)
    (hgap : ∀ (r l : ℕ), r₀ ≤ r → 1 ≤ l → l ≤ r →
      let ξ : ℝ := (l : ℝ) / ((r : ℝ) + (l : ℝ))
      let B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
      let θ : ℝ := (1 + τ * ξ) / B
      let α : ℝ := 1 / (r : ℝ) - c * ξ / (r : ℝ) ^ 2
      let h : ℝ := if r = 2 then 11 / 20 else 1 / 2 - τ
      freeF r (h / (r : ℝ)) θ 0 0 + 10 * δ * ξ / (r : ℝ) ^ 2 ≤ logCosh (α * h) / α) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (r g l : ℕ), r₀ ≤ r → 3 ≤ g → 1 ≤ l → l ≤ r →
      ∃ (N : ℕ) (H : SimpleGraph (Fin N)),
        H.Connected ∧ IsBipartite H ∧ MinDegEq H r ∧ DegeneracyEq H r ∧
        GirthAtLeast H g ∧ MaxDegLe H (2 * r + l) ∧ N ≤ (K * r) ^ (K * g) ∧
        ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
          c₀ * (n : ℝ) ^ (2 - 1 / (r : ℝ) +
            c * ((l : ℝ) / ((r : ℝ) + (l : ℝ))) / (r : ℝ) ^ 2) ≤
            (extremalNumber n H : ℝ) := by
  classical
  obtain ⟨K₀, K, _hK₀_10, hK1, hbud⟩ := exists_balanced_budget hτ0 hτ1 hδ0 hδ1
  refine ⟨K, hK1, fun r g l hr0 hg hl1 hlr => ?_⟩
  have hr : 2 ≤ r := le_trans hr₀ hr0
  have hrl : 1 ≤ r + l := by omega
  set ξ : ℝ := (l : ℝ) / ((r : ℝ) + (l : ℝ))
  set B : ℝ := ((r : ℝ) + (l : ℝ)) / (r : ℝ)
  set D : ℝ := 1 + τ * ξ
  set θ : ℝ := D / B
  set α : ℝ := 1 / (r : ℝ) - c * ξ / (r : ℝ) ^ 2
  set h : ℝ := if r = 2 then 11 / 20 else 1 / 2 - τ
  set w : ℝ := h * Real.sqrt (1 - 1 / (r : ℝ))
  set kc : ℝ := w / 2
  set lam : ℝ := δ * ξ / (r : ℝ) ^ 2
  set Fstar : ℝ := freeF r (h / (r : ℝ)) θ 0 0
  set L₀ : ℕ := (K₀ * r) ^ (K₀ * g)
  obtain ⟨d, hd, hd_pow, hL₀_τ, hL₀_2g, hL₀_coll, hL₀_ball, hL₀_Q, hL₀_log, hN_le⟩ :=
    hbud r g l hr hg hl1 hlr
  have hrr : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrr]
  have hξ0 : 0 < ξ := by dsimp [ξ]; positivity
  have hξ1 : ξ ≤ 1 / 2 := by
    have : (l : ℝ) ≤ (r : ℝ) := by exact_mod_cast hlr
    dsimp [ξ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [this]
  have hB1 : 1 < B := by
    have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
    dsimp [B]; rw [one_lt_div hrr0]; linarith only [this]
  have hD1 : 1 < D := by dsimp [D]; nlinarith only [hτ0, hξ0]
  have hD2 : D < 2 := by dsimp [D]; nlinarith only [hτ0, hτ1, hξ0, hξ1]
  have hθ0 : 0 < θ := div_pos (by linarith only [hD1]) (by linarith only [hB1])
  have hθ_eq : 1 - θ = (1 - τ) * ξ + τ * ξ ^ 2 := by
    dsimp [θ, D, B, ξ]; have hrl_ne : (r : ℝ) + (l : ℝ) ≠ 0 := by positivity
    field_simp [hrr0.ne', hrl_ne]; ring
  have hθ1 : θ ≤ 1 := by
    have : 0 ≤ (1 - τ) * ξ + τ * ξ ^ 2 := add_nonneg (mul_nonneg (by linarith only [hτ1]) hξ0.le)
      (mul_nonneg hτ0.le (sq_nonneg ξ))
    linarith only [hθ_eq, this]
  have hh0 : 0 < h := by dsimp [h]; split_ifs <;> linarith only [hτ1]
  have hh_hi : h ≤ 11 / 20 := by dsimp [h]; split_ifs <;> linarith only [hτ0]
  have hw0 : 0 ≤ w := mul_nonneg hh0.le (Real.sqrt_nonneg _)
  have hw_le : w ≤ h := by
    have : Real.sqrt (1 - 1 / (r : ℝ)) ≤ 1 := by rw [Real.sqrt_le_one, sub_le_self_iff]; positivity
    dsimp [w]; exact (mul_le_mul_of_nonneg_left this hh0.le).trans_eq (mul_one h)
  have hkc0 : 0 ≤ kc := by dsimp [kc]; linarith only [hw0]
  have hDkc_le : D * kc ≤ 1 := by
    have : kc ≤ 11 / 40 := by dsimp [kc]; linarith only [hw_le, hh_hi]
    nlinarith only [hD1, hD2, hkc0, this]
  have hα0 : 0 < α := by
    dsimp [α]
    have h1 : c * ξ ≤ 1 / 16 := by nlinarith only [hc0, hc1, hξ0, hξ1]
    have h2 : c * ξ / (r : ℝ) ^ 2 ≤ 1 / (16 * (r : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hrr0) (by positivity)]
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (r : ℝ))
      linarith only [this]
    have h3 : 1 / (16 * (r : ℝ) ^ 2) < 1 / (r : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hrr0]; nlinarith only [hrr]
    linarith only [h2, h3]
  have hα1 : α < 1 := by
    have : 0 < c * ξ / (r : ℝ) ^ 2 := by positivity
    have : 1 / (r : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hrr
    dsimp [α]; linarith
  have hlam0 : 0 < lam := by dsimp [lam]; positivity
  -- Scalar `(G3)` inequalities.
  set z : ℝ := Real.tanh (α * h)
  set a : ℝ := binRate z / α + 2 * lam
  set η : ℝ := lam
  have hz0 : 0 < z := tanh_pos_of_pos (mul_pos hα0 hh0)
  have hz1 : z < 1 := by
    have hsq := tanh_sq_lt_one (α * h); nlinarith only [hz0, hsq]
  have hI0 : 0 < binRate z := binRate_tanh_pos (mul_pos hα0 hh0)
  have hI_id : binRate z = α * h * z - logCosh (α * h) := binRate_tanh (α * h)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have hIa : binRate z < α * a := by
    dsimp [a]; rw [mul_add, mul_div_cancel₀ _ hα0.ne']; linarith only [mul_pos hα0 hlam0]
  have hF0 : 0 ≤ Fstar := by
    dsimp [Fstar, freeF]
    exact mul_nonneg (inv_nonneg.mpr hθ0.le) (Real.log_nonneg (polyP_ge_one hθ0.le (by norm_num) (by norm_num)))
  have hgap_r : Fstar + 10 * lam ≤ logCosh (α * h) / α := by
    have hg0 := hgap r l hr0 hl1 hlr
    dsimp only [Fstar, lam] at hg0 ⊢
    rw [show 10 * (δ * ξ / (r : ℝ) ^ 2) = 10 * δ * ξ / (r : ℝ) ^ 2 by ring]
    exact hg0
  have hg3_gap : 7 * lam ≤ h * z - Fstar - a - η := by
    have hIa_div : binRate z / α = h * z - logCosh (α * h) / α := by
      rw [hI_id]; field_simp [hα0.ne']
    dsimp [a, η]; rw [hIa_div]; linarith only [hgap_r]
  have ha_lt_hz : a < h * z := by dsimp [η] at hg3_gap; linarith only [hg3_gap, hF0, hlam0]
  have hhz_lt1 : h * z < 11 / 20 := by nlinarith only [hh0, hh_hi, hz0, hz1]
  have ha_log2 : a < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith only [ha_lt_hz, hhz_lt1, this]
  -- Balanced layer sizes and configuration.
  let sz : Fin (d + 1) → ℕ := fun i => layerSz r l L₀ i.val
  have hL₀_pos : 1 ≤ L₀ := by omega
  have hsz_lo : ∀ i : Fin (d + 1), L₀ ≤ sz i := fun i => layerSz_ge_base (by omega) l L₀ i.val
  have hsz_pos : ∀ i : Fin (d + 1), 1 ≤ sz i := fun i => le_trans hL₀_pos (hsz_lo i)
  have hsz_mul : ∀ i : Fin d, r * sz i.succ ≤ (r + l) * sz i.castSucc := fun i =>
    layerSz_mul_le r l L₀ i.val
  have hsz_dbl : ∀ i : Fin d, sz i.succ ≤ 2 * sz i.castSucc := fun i =>
    layerSz_le_two_mul hlr L₀ i.val
  have hsz_D : ∀ i : Fin d, θ * (sz i.succ : ℝ) ≤ D * (sz i.castSucc : ℝ) := fun i =>
    layerSz_theta_le (by omega) (by linarith only [hD1]) L₀ i.val
  have hsz0_gt : (r + l) * sz 0 < r * sz ⟨1, by omega⟩ + r := layerSz_mul_gt (by omega) l L₀ 0
  obtain ⟨π, hZ_le, hQ_le, hup0, hup_ub⟩ := exists_good_cfg hr hl1 hlr hd (h := h) (θ := θ)
    sz hsz_pos hsz_mul hsz_dbl (by
      have h1eq : (1 : Fin (d + 1)) = ⟨1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (show 1 < d + 1 by omega))
      rw [h1eq]; exact hsz0_gt) hL₀_coll (fun i => le_trans hL₀_2g (hsz_lo _))
  -- Eliminate short cycles & parallel edges, then merge components.
  let par₀ := cfgToAssign hrl sz hsz_mul π
  have hQ_g_lt : g * shortCycleCount par₀ g < L₀ := by
    have h1 : g * shortCycleCount par₀ g ≤ 4 * g * ((d + 1) * g * (8 * r) ^ g) := by
      have hm := Nat.mul_le_mul_left g hQ_le
      linarith only [hm, show g * (4 * ((d + 1) * g * (8 * r) ^ g)) =
        4 * g * ((d + 1) * g * (8 * r) ^ g) by ring]
    have h2 : 40 * g * ((d + 1) * g * (8 * r) ^ g) < L₀ := hL₀_Q
    linarith only [h1, h2]
  have hbud_elim : g * shortCycleCount par₀ g + 4 * (4 * r) ^ (g + 1) < r * L₀ := by
    have h2 : 4 * (4 * r) ^ (g + 1) ≤ L₀ := by
      have hb : 8 * (4 * r) ^ (g + 1) < L₀ := hL₀_ball; omega
    have h4 : 2 * L₀ ≤ r * L₀ := Nat.mul_le_mul_right L₀ hr
    omega
  obtain ⟨par₁, h1_up, h1_Q, h1_diff⟩ :=
    eliminate_short_cycles hr hlr hg hsz_lo par₀ hup_ub hbud_elim
  obtain ⟨h1_np, h1_gi⟩ := noParallel_and_girth_of_shortCycleCount_zero hg h1_Q
  obtain ⟨par, hf_up, hf_np, hf_gi, hf_conn, hf_diff⟩ :=
    merge_components hr hd hsz_pos par₁ h1_np h1_gi
      (fun u => (h1_up ⟨0, hd⟩ u).symm ▸ hup0 u)
  let H := slotSimple par
  obtain ⟨hHbip, hHmin, hHdeg, hHmax⟩ := slotSimple_props hd hsz_pos par hf_np
    (fun u => ((hf_up ⟨0, hd⟩ u).trans (h1_up ⟨0, hd⟩ u)).symm ▸ hup0 u)
    (fun i u => by rw [hf_up i u, h1_up i u]; exact hup_ub i u)
  -- Total changed slot occurrences `≤ 7 * L₀`.
  have hdiff_tot : (diffEdges par₀ par).card ≤ 7 * L₀ := by
    have htri : diffEdges par₀ par ⊆ diffEdges par₀ par₁ ∪ diffEdges par₁ par := by
      intro e he; simp only [diffEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at he ⊢
      by_cases h' : par₀ e.1 e.2.1 e.2.2 = par₁ e.1 e.2.1 e.2.2
      · exact Or.inr (h' ▸ he)
      · exact Or.inl h'
    have h1 := (Finset.card_le_card htri).trans (Finset.card_union_le (diffEdges par₀ par₁) (diffEdges par₁ par))
    have hq_le : shortCycleCount par₀ g ≤ g * shortCycleCount par₀ g := Nat.le_mul_of_pos_left _ (by omega)
    have h2L : (diffEdges par₁ par).card ≤ 2 * L₀ := hf_diff
    omega
  -- Upper bound on `log (rootZ π)` from `(BB5)`.
  set Vwt : ℝ := ∑ i : Fin (d + 1), θ ^ i.val * (sz i : ℝ)
  have hVwt_ge : 100 * (L₀ : ℝ) ≤ lam * Vwt := by
    have hlast : θ ^ d * (sz (Fin.last d) : ℝ) ≤ Vwt :=
      Finset.single_le_sum (f := fun i : Fin (d + 1) => θ ^ i.val * (sz i : ℝ))
        (fun i _ => mul_nonneg (pow_nonneg hθ0.le _) (Nat.cast_nonneg _)) (Finset.mem_univ (Fin.last d))
    have hth := layerSz_theta_ge (by omega : 1 ≤ r) hτ0 (by linarith only [hτ1]) hL₀_τ d
    have h1 : (100 / lam) * (L₀ : ℝ) ≤ Vwt := by
      calc (100 / lam) * (L₀ : ℝ) ≤ (1 + τ * ξ / 2) ^ d * (L₀ : ℝ) :=
            mul_le_mul_of_nonneg_right hd_pow (Nat.cast_nonneg _)
        _ ≤ θ ^ d * (sz (Fin.last d) : ℝ) := hth
        _ ≤ Vwt := hlast
    have hm := mul_le_mul_of_nonneg_left h1 hlam0.le
    rw [← mul_assoc, mul_div_cancel₀ _ hlam0.ne'] at hm; exact hm
  have hlogZ_ub : Real.log (rootZ r l h θ hrl d sz hsz_mul π) ≤
      Fstar * (Vwt - (L₀ : ℝ)) + 2 * (L₀ : ℝ) := by
    have hmean := mean_rootZ_le hd hrl hθ0 hθ1 (by linarith only [hD1]) hkc0
      (fun u v hu0 hu1 => freeF_bb2_first hr hl1 hlr hτ0 hτ1 hu0 hu1) sz hsz_pos hsz_mul hsz_D
    have hZ_comb : rootZ r l h θ hrl d sz hsz_mul π ≤
        4 * Real.exp (Fstar * (Vwt - (L₀ : ℝ)) + D * kc * (L₀ : ℝ) +
          ∑ i : Fin d, θ ^ i.val * (Real.log ((((r + l) * sz i.castSucc : ℕ) : ℝ) + 1) +
            Real.log ((sz i.succ : ℝ) + 1))) :=
      hZ_le.trans (mul_le_mul_of_nonneg_left hmean (by norm_num))
    have hlog := Real.log_le_log (rootZ_pos _ _ _ _ _ _ _ _ π) hZ_comb
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hDkc_L : D * kc * (L₀ : ℝ) ≤ (L₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hDkc_le (Nat.cast_nonneg (α := ℝ) L₀); linarith only [this]
    have hlog_sum : Real.log 4 + ∑ i : Fin d, θ ^ i.val *
        (Real.log ((((r + l) * sz i.castSucc : ℕ) : ℝ) + 1) +
          Real.log ((sz i.succ : ℝ) + 1)) ≤ (L₀ : ℝ) := hL₀_log
    linarith only [hlog, hDkc_L, hlog_sum]
  -- `H` cannot embed into any Hamming host satisfying `(G4)`.
  obtain ⟨m₀, hm₀, hhost⟩ := exists_hamming_host hz0 hz1 ha0 ha_log2 hlam0 hIa hα1
    (∑ i : Fin (d + 1), sz i)
  have hhost_free : ∀ m : ℕ, m₀ ≤ m → ∃ SX SY : (Fin m → Bool) → Bool,
      ((Fintype.card { x : Fin m → Bool // SX x = true } : ℝ) +
        (Fintype.card { y : Fin m → Bool // SY y = true } : ℝ) ≤ 3 * Real.exp (a * (m : ℝ))) ∧
      Real.exp ((2 * a - binRate z - (α * a - binRate z) / 2) * (m : ℝ)) ≤
        ((hammingGraph z SX SY).edgeCount : ℝ) ∧
      IsHFree H (hammingGraph z SX SY).toSimpleGraph := by
    intro m hm
    obtain ⟨SX, SY, hV, hE, hg4⟩ := hhost m hm
    exact ⟨SX, SY, hV, hE, degree_no_hamming_copy hr hrl hL₀_pos (le_trans hm₀ hm)
      hh0 hh_hi hθ0 hθ1 hz1 hF0 hlam0 hhz_lt1 hg3_gap sz rfl hsz_mul π par hdiff_tot
      hVwt_ge hlogZ_ub SX SY hg4⟩
  -- Transfer from `SlotVert sz` to `Fin N`.
  let N := Fintype.card (SlotVert sz)
  have hN_card : N ≤ (K * r) ^ (K * g) := by
    simpa [N, SlotVert, Fintype.card_sigma, Fintype.card_fin] using hN_le
  have hnoiso : ∀ v : SlotVert sz, ∃ w : SlotVert sz, H.Adj v w := fun v => by
    have hpos : 0 < (H.neighborFinset v).card := by
      have h1 := hHmin.1 v
      rw [Set.ncard_eq_toFinset_card'] at h1
      have heq : (H.neighborSet v).toFinset = H.neighborFinset v := by ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [heq] at h1; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (SimpleGraph.mem_neighborFinset H _ _).mp hw⟩
  obtain ⟨c₀, hc₀, N₀, hN₀⟩ := extremalNumber_ge_of_no_hamming_copy H hnoiso ha0 hα1
    (by linarith only [hIa]) hm₀ hhost_free
  obtain ⟨HN, h1, h2, h3, h4, h5, h6, hex_eq⟩ :=
    iso_fin_transfer H hf_conn hHbip hHmin hHdeg hf_gi hHmax
  refine ⟨N, HN, h1, h2, h3, h4, h5, h6, hN_card, c₀, hc₀, N₀, fun n hn => ?_⟩
  have hexp_eq : 2 - α = 2 - 1 / (r : ℝ) + c * ((l : ℝ) / ((r : ℝ) + (l : ℝ))) / (r : ℝ) ^ 2 := by
    dsimp [α, ξ]; ring
  rw [← hexp_eq, ← hex_eq n]; exact hN₀ n hn

/-- Theorem 8 (`degree`): connected bipartite `r`-degenerate graphs of minimum degree `r`,
    girth at least `g`, maximum degree at most `2r + l`, and order at most `(Kr)^{Kg}`
    achieving Turán exponent `2 - 1/r + ξ/(16 r^2)` uniformly, and `2 - 1/r + (1 - ε) ξ/(8 r^2)`
    for all sufficiently large `r`. -/
theorem theorem_degree :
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
              (extremalNumber n H : ℝ)) := by
  constructor
  · obtain ⟨K, hK, hmain⟩ := theorem_degree_core (1 / 16) (1 / 1000) (1 / 10 ^ 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      2 le_rfl (fun r l hr hl1 hlr => freeF_bb4_uniform hr hl1 hlr)
    refine ⟨K, hK, fun r g l hr hg hl1 hlr => ?_⟩
    obtain ⟨N, H, h1, h2, h3, h4, h5, h6, h7, c₀, hc₀, N₀, hN₀⟩ := hmain r g l hr hg hl1 hlr
    refine ⟨N, H, h1, h2, h3, h4, h5, h6, h7, c₀, hc₀, N₀, fun n hn => ?_⟩
    have heq : 2 - 1 / (r : ℝ) + (1 / 16 : ℝ) * ((l : ℝ) / ((r : ℝ) + (l : ℝ))) / (r : ℝ) ^ 2 =
        2 - 1 / (r : ℝ) + ((l : ℝ) / ((r : ℝ) + (l : ℝ))) / (16 * (r : ℝ) ^ 2) := by ring
    rw [← heq]; exact hN₀ n hn
  · intro ε hε0 hε1
    obtain ⟨τ, δ, r₀, hτ0, hτ1, hδ0, hδ1, hr₀3, hgap⟩ := freeF_bb4_asymptotic hε0 hε1
    obtain ⟨K, hK, hmain⟩ := theorem_degree_core ((1 - ε) / 8) τ δ
      (by linarith only [hε1]) (by linarith only [hε0]) hτ0 hτ1 hδ0 hδ1
      r₀ (by omega) hgap
    refine ⟨K, r₀, hK, by omega, fun r g l hr hg hl1 hlr => ?_⟩
    obtain ⟨N, H, h1, h2, h3, h4, h5, h6, h7, c₀, hc₀, N₀, hN₀⟩ := hmain r g l hr hg hl1 hlr
    refine ⟨N, H, h1, h2, h3, h4, h5, h6, h7, c₀, hc₀, N₀, fun n hn => ?_⟩
    have heq : 2 - 1 / (r : ℝ) + (1 - ε) / 8 * ((l : ℝ) / ((r : ℝ) + (l : ℝ))) / (r : ℝ) ^ 2 =
        2 - 1 / (r : ℝ) + (1 - ε) * ((l : ℝ) / ((r : ℝ) + (l : ℝ))) / (8 * (r : ℝ) ^ 2) := by ring
    rw [← heq]; exact hN₀ n hn

end BalancedAndSwitching

end

end Layered
