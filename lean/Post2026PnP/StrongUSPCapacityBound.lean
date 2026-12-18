import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic

/-!
# Track 17 — Module 15: Universal Strong-USP Capacity Ceiling `(3/2)^{4/3}`,
CKSU Barrier `ω_CKSU ≥ 10 log_3(2) - 4`, Char-2 `Hdet_1` Slice-Rank Criterion,
& Explicit `B_{3q^2}` Block-Tensor Refutation

Self-contained, zero-black-box Lean 4 formalization of the main theorems of
*"Tight Universal Upper Bounds for All Strong Uniquely Solvable Puzzles via the
𝔽₂² Group Algebra"*:

1. **Section 1 — Strong USPs & CKSU Permutation-Lifting:** `IsStrongUSP`, `permLift`,
   `permLift_zero_off_diagonal`, three-fold cyclic symmetrization `symmPermLift`, and
   Cartesian powers `powSymmPermLift` with exact balanced symbol counts.
2. **Section 2 — Slice Rank, Tao's Diagonal Lemma, & Exact `𝔽₂` / `W₃^{⊗m}` Bound:**
   `Tensor3`, `IsSlice`, `HasSliceRankLe`, `sliceRank_mono_restriction`,
   `tao_diagonal_sliceRank_ge`, `sliceRank_diag_eq`, `w3TensorPow`, `groupTensorF2Pow`,
   `sliceRank_W3_pow_le`, `groupTensorF2Pow_sliceRank_le`, `three_mul_binom_sum_le`.
3. **Section 3 — Exact `𝔽₂²` Embedding, Behrend 1946 3-AP-Free Theorem, Universal Strong-USP
   Ceiling, & CKSU Barrier:** `balanced_local_susp_embeds_groupTensorF2`, `behrend_3ap_free`,
   `behrend_coordinate_restriction`, `strong_usp_factorial_bound`,
   `strong_usp_card_lt_exp_three_halves`, and `cksu_omega_ge_ten_log3_two_sub_four`.
4. **Section 4 — Universal Char-2 `Hdet₁` Slice-Rank Theorem & `B_{3q^2}` Refutation:**
   `char2_hdet1_ne_zero_implies_sliceRank_eq`, `strong_usp_support_tensor_char2_sliceRank_eq`,
   `Mnt3_hdet1_eq_one`, `Mnt3_non_tight`, `T6_sliceRank_le_five`,
   `block_tensor_B3q2_sliceRank_refutation`, and `twisted_B3q2_hdet1_eq_zero`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `maxHeartbeats`.
-/

namespace Post2026PnP
namespace StrongUSPCapacityBound

open scoped BigOperators

/-! ### Section 1: Strong USPs, Permutation-Lifting, & Three-Fold Cyclic Symmetrization -/

/-- Exact 2-of-3 forbidden symbol condition at a single coordinate in `Fin 3`. -/
def ExactTwo (a b c : Fin 3) : Prop :=
  (a = 0 ∧ b = 1 ∧ c ≠ 2) ∨ (a = 0 ∧ b ≠ 1 ∧ c = 2) ∨ (a ≠ 0 ∧ b = 1 ∧ c = 2)

instance instDecidableExactTwo (a b c : Fin 3) : Decidable (ExactTwo a b c) := by
  unfold ExactTwo; infer_instance

lemma not_exactTwo_diag (a : Fin 3) : ¬ ExactTwo a a a := by fin_cases a <;> decide

lemma exactTwo_add_one (a b c : Fin 3) : ExactTwo (a + 1) (b + 1) (c + 1) ↔ ExactTwo b c a := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma exactTwo_add_two (a b c : Fin 3) : ExactTwo (a + 2) (b + 2) (c + 2) ↔ ExactTwo c a b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Three rows over an index type `κ` avoid the forbidden 2-of-3 pattern at every coordinate. -/
def RowCompatible {κ : Type*} (u v w : κ → Fin 3) : Prop := ∀ j : κ, ¬ ExactTwo (u j) (v j) (w j)

instance instDecidableRowCompatible {κ : Type*} [Fintype κ] (u v w : κ → Fin 3) :
    Decidable (RowCompatible u v w) := by unfold RowCompatible; infer_instance

lemma rowCompatible_diag {κ : Type*} (u : κ → Fin 3) : RowCompatible u u u :=
  fun j => not_exactTwo_diag (u j)

/-- Standard CKSU Strong Uniquely Solvable Puzzle predicate. -/
def IsStrongUSP {s k : ℕ} (U : Fin s → Fin k → Fin 3) : Prop :=
  ∀ π σ : Equiv.Perm (Fin s),
    (∀ i : Fin s, ∀ j : Fin k, ¬ ExactTwo (U i j) (U (π i) j) (U (σ i) j)) →
    π = 1 ∧ σ = 1

/-- Equivalent three-permutation characterization of a Strong USP. -/
lemma isStrongUSP_iff_three_perms {s k : ℕ} (U : Fin s → Fin k → Fin 3) :
    IsStrongUSP U ↔
      ∀ π₁ π₂ π₃ : Equiv.Perm (Fin s),
        (∀ r : Fin s, RowCompatible (U (π₁ r)) (U (π₂ r)) (U (π₃ r))) →
        π₁ = π₂ ∧ π₂ = π₃ := by
  constructor
  · intro hU π₁ π₂ π₃ hcomp
    rcases hU (π₂ * π₁⁻¹) (π₃ * π₁⁻¹) (fun i j => by
      simpa [Equiv.Perm.mul_apply] using hcomp (π₁⁻¹ i) j) with ⟨h1, h2⟩
    have h12 : π₁ = π₂ := by simpa [mul_assoc] using (congrArg (· * π₁) h1).symm
    have h13 : π₁ = π₃ := by simpa [mul_assoc] using (congrArg (· * π₁) h2).symm
    exact ⟨h12, h12.symm.trans h13⟩
  · intro h3 π σ hcomp
    have h := h3 1 π σ (fun r j => hcomp r j)
    exact ⟨h.1.symm, h.2.symm.trans h.1.symm⟩

/-- A local Strong USP has no off-diagonal compatible triples. -/
def IsLocalStrongUSP {I κ : Type*} (V : I → κ → Fin 3) : Prop :=
  ∀ a b c : I, RowCompatible (V a) (V b) (V c) → a = b ∧ b = c

/-- CKSU permutation-lift concatenating rows of `U` in permutation order into width `s * k`. -/
def permLift {s k : ℕ} (U : Fin s → Fin k → Fin 3) :
    Equiv.Perm (Fin s) → Fin (s * k) → Fin 3 :=
  fun α idx => let p := finProdFinEquiv.symm idx; U (α p.1) p.2

/-- Permutation-lifting turns every Strong USP (tight or non-tight) into a 100% diagonal
(local) Strong USP of size `s!` and width `s * k` with zero off-diagonal triples. -/
theorem permLift_zero_off_diagonal {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) (α β γ : Equiv.Perm (Fin s)) :
    RowCompatible (permLift U α) (permLift U β) (permLift U γ) ↔ α = β ∧ β = γ := by
  constructor
  · intro hcomp
    exact (isStrongUSP_iff_three_perms U).mp hU α β γ fun r j => by
      simpa [permLift] using hcomp (finProdFinEquiv (r, j))
  · rintro ⟨rfl, rfl⟩
    exact rowCompatible_diag _

theorem permLift_isLocalStrongUSP {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) : IsLocalStrongUSP (permLift U) :=
  fun α β γ h => (permLift_zero_off_diagonal hU α β γ).mp h

theorem permLift_injective {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) : Function.Injective (permLift U) := fun α β hEq =>
  ((permLift_zero_off_diagonal hU α β β).mp (by rw [hEq]; exact rowCompatible_diag _)).1

/-- Three-fold cyclic symmetrization of `permLift U`, of size `(s!)^3` and width `3 * s * k`. -/
def symmPermLift {s k : ℕ} (U : Fin s → Fin k → Fin 3) :
    (Equiv.Perm (Fin s) × Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) →
    (Fin 3 × Fin s × Fin k) → Fin 3 :=
  fun p coord =>
    match coord.1 with
    | ⟨0, _⟩ => U (p.1 coord.2.1) coord.2.2
    | ⟨1, _⟩ => U (p.2.1 coord.2.1) coord.2.2 + 1
    | ⟨2, _⟩ => U (p.2.2 coord.2.1) coord.2.2 + 2

lemma symmPermLift_isLocalStrongUSP {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) : IsLocalStrongUSP (symmPermLift U) := by
  intro a b c hcomp
  rw [isStrongUSP_iff_three_perms] at hU
  have h0 := hU a.1 b.1 c.1 (fun r j => hcomp (0, r, j))
  have h1 := hU b.2.1 c.2.1 a.2.1 (fun r j => by
    simpa [symmPermLift, exactTwo_add_one] using hcomp (1, r, j))
  have h2 := hU c.2.2 a.2.2 b.2.2 (fun r j => by
    simpa [symmPermLift, exactTwo_add_two] using hcomp (2, r, j))
  exact ⟨Prod.ext h0.1 (Prod.ext (h1.2.symm.trans h1.1.symm) h2.2),
         Prod.ext h0.2 (Prod.ext h1.1 (h2.2.symm.trans h2.1.symm))⟩

lemma symmPermLift_symbol_count {s k : ℕ} (U : Fin s → Fin k → Fin 3)
    (p : Equiv.Perm (Fin s) × Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) (t : Fin 3) :
    (Finset.univ.filter (fun coord : Fin 3 × Fin s × Fin k => symmPermLift U p coord = t)).card =
      s * k := by
  have hcount : ∀ (π : Equiv.Perm (Fin s)) (c : Fin 3),
      (Finset.univ.filter (fun q : Fin s × Fin k => U (π q.1) q.2 + c = t)).card =
        (Finset.univ.filter (fun q : Fin s × Fin k => U q.1 q.2 = t - c)).card := fun π c => by
    refine Finset.card_bij (fun q _ => (π q.1, q.2)) ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact eq_sub_of_add_eq hq
    · intro q₁ _ q₂ _ h; rcases Prod.mk.inj h with ⟨h1, h2⟩; exact Prod.ext (π.injective h1) h2
    · intro q hq; refine ⟨(π.symm q.1, q.2), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; simp [hq]
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h0 : (∑ q : Fin s × Fin k, if symmPermLift U p (0, q) = t then 1 else 0) =
      (Finset.univ.filter (fun q : Fin s × Fin k => U q.1 q.2 = t)).card := by
    have := hcount p.1 0
    simp only [add_zero, sub_zero] at this
    rw [← this, Finset.card_filter]; rfl
  have h1 : (∑ q : Fin s × Fin k, if symmPermLift U p (1, q) = t then 1 else 0) =
      (Finset.univ.filter (fun q : Fin s × Fin k => U q.1 q.2 = t - 1)).card := by
    rw [← hcount p.2.1 1, Finset.card_filter]; rfl
  have h2 : (∑ q : Fin s × Fin k, if symmPermLift U p (2, q) = t then 1 else 0) =
      (Finset.univ.filter (fun q : Fin s × Fin k => U q.1 q.2 = t - 2)).card := by
    rw [← hcount p.2.2 2, Finset.card_filter]; rfl
  rw [h0, h1, h2]
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have hone : ∀ q : Fin s × Fin k,
      (if U q.1 q.2 = t then 1 else 0) + (if U q.1 q.2 = t - 1 then 1 else 0) +
        (if U q.1 q.2 = t - 2 then 1 else 0) = 1 := fun q => by
    generalize U q.1 q.2 = a; fin_cases t <;> fin_cases a <;> decide
  simp [hone]

/-- `N`-th Cartesian power of `symmPermLift U`, of size `(s!)^(3N)` and width `3 * s * k * N`. -/
def powSymmPermLift {s k : ℕ} (U : Fin s → Fin k → Fin 3) (N : ℕ) :
    (Fin N → Equiv.Perm (Fin s) × Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) →
    (Fin N × Fin 3 × Fin s × Fin k) → Fin 3 :=
  fun f coord => symmPermLift U (f coord.1) coord.2

lemma powSymmPermLift_isLocalStrongUSP {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) (N : ℕ) : IsLocalStrongUSP (powSymmPermLift U N) := fun a b c hcomp =>
  have h : ∀ n : Fin N, a n = b n ∧ b n = c n := fun n =>
    symmPermLift_isLocalStrongUSP hU (a n) (b n) (c n) (fun coord => hcomp (n, coord))
  ⟨funext fun n => (h n).1, funext fun n => (h n).2⟩

lemma powSymmPermLift_symbol_count {s k : ℕ} (U : Fin s → Fin k → Fin 3) (N : ℕ)
    (f : Fin N → Equiv.Perm (Fin s) × Equiv.Perm (Fin s) × Equiv.Perm (Fin s)) (t : Fin 3) :
    (Finset.univ.filter (fun coord : Fin N × Fin 3 × Fin s × Fin k =>
      powSymmPermLift U N f coord = t)).card = s * k * N := by
  unfold powSymmPermLift
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have h : ∀ n : Fin N,
      (∑ x : Fin 3 × Fin s × Fin k, if symmPermLift U (f n) x = t then 1 else 0) = s * k := fun n => by
    rw [← Finset.card_filter]; exact symmPermLift_symbol_count U (f n) t
  simp [h, mul_comm]

/-! ### Section 2: Slice Rank, Tao's Diagonal Lemma, & Exact `W₃^{⊗m}` / `𝔽₂` Bound -/

/-- A 3-tensor over `K` indexed by `I × J × L`. -/
abbrev Tensor3 (K I J L : Type*) := I → J → L → K

/-- A 3-tensor is a slice if it factors as a vector in one mode times a matrix in the other two. -/
def IsSlice {K I J L : Type*} [Mul K] (S : Tensor3 K I J L) : Prop :=
  (∃ (u : I → K) (B : J → L → K), ∀ i j l, S i j l = u i * B j l) ∨
  (∃ (v : J → K) (A : I → L → K), ∀ i j l, S i j l = v j * A i l) ∨
  (∃ (w : L → K) (C : I → J → K), ∀ i j l, S i j l = w l * C i j)

lemma isSlice_zero {K I J L : Type*} [MulZeroClass K] : IsSlice (0 : Tensor3 K I J L) :=
  Or.inl ⟨0, 0, fun _ _ _ => by simp⟩

/-- A 3-tensor has slice rank at most `r` if it is a sum of `r` slices. -/
def HasSliceRankLe {K I J L : Type*} [Semiring K] (T : Tensor3 K I J L) (r : ℕ) : Prop :=
  ∃ S : Fin r → Tensor3 K I J L,
    (∀ t, IsSlice (S t)) ∧ ∀ i j l, T i j l = ∑ t : Fin r, S t i j l

lemma hasSliceRankLe_mono {K I J L : Type*} [Semiring K] {T : Tensor3 K I J L}
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (h : HasSliceRankLe T r₁) : HasSliceRankLe T r₂ := by
  rcases h with ⟨S, hS, hT⟩
  refine ⟨fun t => if ht : t.1 < r₁ then S ⟨t.1, ht⟩ else 0,
    fun t => by by_cases ht : t.1 < r₁ <;> simp [ht, hS, isSlice_zero], fun i j l => ?_⟩
  rw [hT i j l]
  symm
  calc (∑ t : Fin r₂, (if ht : t.1 < r₁ then S ⟨t.1, ht⟩ else 0) i j l)
      = ∑ t ∈ Finset.univ.filter (fun t : Fin r₂ => t.1 < r₁),
          (if ht : t.1 < r₁ then S ⟨t.1, ht⟩ else 0) i j l := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_
        have hnot : ¬ t.1 < r₁ := by simpa using ht
        simp [hnot]
    _ = ∑ t : Fin r₁, S t i j l := by
        refine Finset.sum_bij (fun t ht => ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
          (fun b _ => ⟨⟨b.1, lt_of_lt_of_le b.2 hr⟩, by simp [b.2], by ext; rfl⟩)
          (fun t ht => by simp [(Finset.mem_filter.mp ht).2])

/-- Every `I × J × L` tensor has slice rank at most `Fintype.card I` via mode-1 slices. -/
lemma hasSliceRankLe_card_left {K I J L : Type*} [Semiring K] [Fintype I] [DecidableEq I]
    (T : Tensor3 K I J L) : HasSliceRankLe T (Fintype.card I) := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨fun t i j l => (if i = e t then (1 : K) else 0) * T (e t) j l,
    fun t => Or.inl ⟨fun i => if i = e t then 1 else 0, fun j l => T (e t) j l, fun _ _ _ => rfl⟩,
    fun i j l => ?_⟩
  rw [Finset.sum_eq_single (e.symm i)]
  · simp
  · intro b _ hb; simp [show i ≠ e b from fun h => hb (by rw [h]; simp)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Coordinate pullback preserves slice rank without requiring injectivity. -/
theorem sliceRank_mono_pullback {K I J L I' J' L' : Type*} [Semiring K]
    {T : Tensor3 K I J L} {T' : Tensor3 K I' J' L'} {r : ℕ}
    (f : I' → I) (g : J' → J) (h : L' → L)
    (hEq : ∀ i' j' l', T' i' j' l' = T (f i') (g j') (h l'))
    (hT : HasSliceRankLe T r) : HasSliceRankLe T' r := by
  rcases hT with ⟨S, hS, hsum⟩
  refine ⟨fun t i' j' l' => S t (f i') (g j') (h l'), fun t => ?_, fun i' j' l' => by rw [hEq, hsum]⟩
  rcases hS t with ⟨u, B, h1⟩ | ⟨v, A, h2⟩ | ⟨w, C, h3⟩
  · exact Or.inl ⟨u ∘ f, fun j' l' => B (g j') (h l'), fun _ _ _ => h1 _ _ _⟩
  · exact Or.inr (Or.inl ⟨v ∘ g, fun i' l' => A (f i') (h l'), fun _ _ _ => h2 _ _ _⟩)
  · exact Or.inr (Or.inr ⟨w ∘ h, fun i' j' => C (f i') (g j'), fun _ _ _ => h3 _ _ _⟩)

/-- General linear restriction `(A ⊗ B ⊗ C)(T) = T'`. -/
def IsRestriction {K I J L I' J' L' : Type*} [Fintype I] [Fintype J] [Fintype L]
    [CommSemiring K] (T : Tensor3 K I J L) (T' : Tensor3 K I' J' L') : Prop :=
  ∃ (A : I' → I → K) (B : J' → J → K) (C : L' → L → K),
    ∀ i' j' l', T' i' j' l' = ∑ i : I, ∑ j : J, ∑ l : L, A i' i * B j' j * C l' l * T i j l

/-- Slice rank is monotone under arbitrary linear restrictions. -/
theorem sliceRank_mono_restriction {K I J L I' J' L' : Type*}
    [Fintype I] [Fintype J] [Fintype L] [CommSemiring K]
    {T : Tensor3 K I J L} {T' : Tensor3 K I' J' L'} {r : ℕ}
    (hR : IsRestriction T T') (hT : HasSliceRankLe T r) : HasSliceRankLe T' r := by
  rcases hR with ⟨A, B, C, hEq⟩
  rcases hT with ⟨S, hS, hsum⟩
  refine ⟨fun t i' j' l' => ∑ i : I, ∑ j : J, ∑ l : L, A i' i * B j' j * C l' l * S t i j l,
    fun t => ?_, fun i' j' l' => ?_⟩
  · rcases hS t with ⟨u, M, h1⟩ | ⟨v, M, h2⟩ | ⟨w, M, h3⟩
    · refine Or.inl ⟨fun i' => ∑ i : I, A i' i * u i,
        fun j' l' => ∑ j : J, ∑ l : L, B j' j * C l' l * M j l, fun i' j' l' => ?_⟩
      simp_rw [h1, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by ring
    · refine Or.inr (Or.inl ⟨fun j' => ∑ j : J, B j' j * v j,
        fun i' l' => ∑ i : I, ∑ l : L, A i' i * C l' l * M i l, fun i' j' l' => ?_⟩)
      simp_rw [h2, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by ring
    · refine Or.inr (Or.inr ⟨fun l' => ∑ l : L, C l' l * w l,
        fun i' j' => ∑ i : I, ∑ j : J, A i' i * B j' j * M i j, fun i' j' l' => ?_⟩)
      simp_rw [h3, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => by ring
  · rw [hEq]
    simp_rw [hsum, Finset.mul_sum]
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]

/-- Diagonal 3-tensor with entries `d i` on `(i, i, i)` and `0` off-diagonal. -/
def diagTensor {K I : Type*} [Zero K] [DecidableEq I] (d : I → K) : Tensor3 K I I I :=
  fun i j l => if i = j ∧ j = l then d i else 0

/-- Pivot-projection lemma: every subspace `V ≤ (I → K)` of dimension `d` projects surjectively
onto some coordinate subset `S ⊆ I` of cardinality `d`. Works over every field `K` (including `𝔽₂`). -/
private lemma exists_pivot_finset_surjective {K I : Type*} [Field K] [Fintype I] [DecidableEq I] :
    ∀ (d : ℕ) (V : Submodule K (I → K)), Module.finrank K V = d →
      ∃ S : Finset I, S.card = d ∧
        Function.Surjective (fun v : V => fun i : S => (v : I → K) i.1) := by
  intro d; induction d with
  | zero =>
    intro V _
    exact ⟨∅, Finset.card_empty, fun _ => ⟨0, funext fun i => absurd i.2 (Finset.notMem_empty _)⟩⟩
  | succ m ih =>
    intro V hdim
    have ⟨v₀, hv₀⟩ : ∃ v : V, (v : I → K) ≠ 0 := by
      by_contra h; push Not at h
      have hbot : V = ⊥ := by
        ext x; simp only [Submodule.mem_bot]
        exact ⟨fun hx => h ⟨x, hx⟩, fun hx => hx ▸ V.zero_mem⟩
      rw [hbot, finrank_bot] at hdim; omega
    have ⟨i₀, hi₀⟩ : ∃ i₀ : I, (v₀ : I → K) i₀ ≠ 0 := Function.ne_iff.mp hv₀
    let eval₀ : V →ₗ[K] K :=
      { toFun := fun v => (v : I → K) i₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hsurj₀ : Function.Surjective eval₀ := fun c =>
      ⟨(c * ((v₀ : I → K) i₀)⁻¹) • v₀, by
        change (c * ((v₀ : I → K) i₀)⁻¹) * (v₀ : I → K) i₀ = c
        rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker eval₀
    rw [LinearMap.range_eq_top.mpr hsurj₀, finrank_top, Module.finrank_self, hdim] at hrn
    let W : Submodule K (I → K) := (LinearMap.ker eval₀).map V.subtype
    have hWdim : Module.finrank K W = m := by rw [Submodule.finrank_map_subtype_eq]; omega
    rcases ih W hWdim with ⟨S', hS'card, hS'surj⟩
    have hi₀_not_mem : i₀ ∉ S' := fun hmem => by
      rcases hS'surj (fun _ => (1 : K)) with ⟨w, hw⟩
      have hw1 : (w : I → K) i₀ = 1 := congrFun hw ⟨i₀, hmem⟩
      rcases w.2 with ⟨w', hw'ker, hw'eq⟩
      exact one_ne_zero (hw1.symm.trans (hw'eq ▸ hw'ker))
    refine ⟨insert i₀ S', by rw [Finset.card_insert_of_notMem hi₀_not_mem, hS'card], fun f => ?_⟩
    let c : K := f ⟨i₀, Finset.mem_insert_self i₀ S'⟩ * ((v₀ : I → K) i₀)⁻¹
    let g : S' → K := fun j => f ⟨j.1, Finset.mem_insert_of_mem j.2⟩ - c * (v₀ : I → K) j.1
    rcases hS'surj g with ⟨w, hw⟩
    rcases w.2 with ⟨w', hw'ker, hw'eq⟩
    refine ⟨c • v₀ + w', funext fun j => ?_⟩
    rcases Finset.mem_insert.mp j.2 with hj0 | hj'
    · have hj_eq : j = ⟨i₀, Finset.mem_insert_self i₀ S'⟩ := Subtype.ext hj0
      rw [hj_eq]
      change c * (v₀ : I → K) i₀ + (w' : I → K) i₀ = f ⟨i₀, _⟩
      rw [show (w' : I → K) i₀ = 0 from hw'ker, add_zero]
      dsimp [c]; rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
    · have hwj : (w' : I → K) j.1 = g ⟨j.1, hj'⟩ := by
        change (V.subtype w' : I → K) j.1 = g ⟨j.1, hj'⟩
        rw [hw'eq]; exact congrFun hw ⟨j.1, hj'⟩
      change c * (v₀ : I → K) j.1 + (w' : I → K) j.1 = f j
      rw [hwj]; dsimp [g]; ring

/-- Tao's Diagonal Lemma: every nonvanishing diagonal tensor on `I` has slice rank at least `|I|`
over every field `K`. -/
theorem tao_diagonal_sliceRank_ge {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (d : I → K) (hd : ∀ i, d i ≠ 0) {r : ℕ} (hT : HasSliceRankLe (diagTensor d) r) :
    Fintype.card I ≤ r := by
  classical
  rcases hT with ⟨S, hS, hEq⟩
  let P₁ : Fin r → Prop := fun t => ∃ (u : I → K) (B : I → I → K), ∀ i j l, S t i j l = u i * B j l
  let P₂ : Fin r → Prop := fun t => ¬ P₁ t ∧ ∃ (v : I → K) (A : I → I → K), ∀ i j l, S t i j l = v j * A i l
  let P₃ : Fin r → Prop := fun t => ¬ P₁ t ∧ ¬ P₂ t
  let I₁ := Finset.univ.filter P₁
  let I₂ := Finset.univ.filter P₂
  let I₃ := Finset.univ.filter P₃
  have hdisj12 : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2.1 h1)
  have hdisj123 : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_left.mpr fun t ht12 ht3 => by
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P₃] at ht12 ht3
    exact ht12.elim ht3.1 ht3.2
  have hunion : (I₁ ∪ I₂) ∪ I₃ = Finset.univ := by
    ext t
    simp only [I₁, I₂, I₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P₃]
    by_cases h1 : P₁ t <;> by_cases h2 : P₂ t <;> simp [h1, h2]
  have hcard : I₁.card + I₂.card + I₃.card = r := by
    rw [← Finset.card_union_of_disjoint hdisj12, ← Finset.card_union_of_disjoint hdisj123,
        hunion, Finset.card_univ, Fintype.card_fin]
  have hP₃ : ∀ t ∈ I₃, ∃ (w : I → K) (C : I → I → K), ∀ i j l, S t i j l = w l * C i j := fun t ht => by
    simp only [I₃, Finset.mem_filter, Finset.mem_univ, true_and, P₃] at ht
    rcases hS t with h1 | h2 | h3
    · exact absurd h1 ht.1
    · exact absurd ⟨ht.1, h2⟩ ht.2
    · exact h3
  choose u₁ B₁ hu₁ using fun t : I₁ => (Finset.mem_filter.mp t.2).2
  choose v₂ A₂ hv₂ using fun t : I₂ => (Finset.mem_filter.mp t.2).2.2
  choose w₃ C₃ hw₃ using fun t : I₃ => hP₃ t.1 t.2
  let φ : (I → K) →ₗ[K] (I₃ → K) :=
    { toFun := fun x t => ∑ l : I, w₃ t l * x l
      map_add' := fun x y => funext fun t => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => funext fun t => by
        simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring }
  let V := LinearMap.ker φ
  have hVdim : Fintype.card I ≤ Module.finrank K V + I₃.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_pi] at hrn
    have hrange : Module.finrank K (LinearMap.range φ) ≤ I₃.card :=
      (Submodule.finrank_le _).trans (by rw [Module.finrank_pi]; simp)
    dsimp [V]; omega
  rcases exists_pivot_finset_surjective (Module.finrank K V) V rfl with ⟨P, hPcard, hPsurj⟩
  rcases hPsurj (fun _ => (1 : K)) with ⟨xV, hxV⟩
  let x : I → K := xV.1
  have hxP : ∀ i ∈ P, x i = 1 := fun i hi => congrFun hxV ⟨i, hi⟩
  have hxker : ∀ t : I₃, ∑ l : I, w₃ t l * x l = 0 := fun t => congrFun xV.2 t
  let M : (I → K) →ₗ[K] (I → K) :=
    { toFun := fun y i => d i * x i * y i
      map_add' := fun _ _ => funext fun _ => by simp [mul_add]
      map_smul' := fun _ _ => funext fun _ => by simp; ring }
  have hM_range_ge : P.card ≤ Module.finrank K (LinearMap.range M) := by
    let proj : LinearMap.range M →ₗ[K] (P → K) :=
      { toFun := fun z p => (z : I → K) p.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hsurj : Function.Surjective proj := fun z =>
      ⟨⟨M (fun i => if hi : i ∈ P then (d i)⁻¹ * z ⟨i, hi⟩ else 0), ⟨_, rfl⟩⟩, funext fun p => by
        change d p.1 * x p.1 * (if hi : p.1 ∈ P then (d p.1)⁻¹ * z ⟨p.1, hi⟩ else 0) = z p
        rw [hxP p.1 p.2, mul_one, dif_pos p.2, ← mul_assoc, mul_inv_cancel₀ (hd p.1), one_mul]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker proj
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi] at hrn
    simp only [Fintype.card_coe] at hrn; omega
  let gen : Sum I₁ I₂ → (I → K) := Sum.elim (fun t => u₁ t) (fun t i => ∑ l : I, A₂ t i l * x l)
  have hM_range_le_span : LinearMap.range M ≤ Submodule.span K (Set.range gen) := by
    rintro _ ⟨y, rfl⟩
    have hdecomp : M y =
        (∑ t : I₁, (∑ j : I, (∑ l : I, B₁ t j l * x l) * y j) • gen (Sum.inl t)) +
        (∑ t : I₂, (∑ j : I, v₂ t j * y j) • gen (Sum.inr t)) := by
      ext i
      have hMi : M y i = ∑ j : I, (∑ l : I, diagTensor d i j l * x l) * y j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp [M, diagTensor]
          · intro l _ hl; simp [diagTensor, Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj
          have h0 : ∑ l : I, diagTensor d i j l * x l = 0 :=
            Finset.sum_eq_zero fun l _ => by simp [diagTensor, Ne.symm hj]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hMi]
      simp_rw [hEq]
      have hsplit : ∀ j l, (∑ t : Fin r, S t i j l) * x l =
          (∑ t : I₁, S t.1 i j l * x l) + (∑ t : I₂, S t.1 i j l * x l) +
          (∑ t : I₃, S t.1 i j l * x l) := fun j l => by
        rw [Finset.sum_mul, ← hunion, Finset.sum_union hdisj123, Finset.sum_union hdisj12,
            ← Finset.sum_coe_sort I₁, ← Finset.sum_coe_sort I₂, ← Finset.sum_coe_sort I₃]
      simp_rw [hsplit, Finset.sum_add_distrib, add_mul]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h3zero : (∑ j : I, (∑ l : I, ∑ t : I₃, S t.1 i j l * x l) * y j) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have : ∑ l : I, ∑ t : I₃, S t.1 i j l * x l = 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun t _ => ?_
            have hfac : ∑ l : I, S t.1 i j l * x l = C₃ t i j * ∑ l : I, w₃ t l * x l := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [hw₃ t i j l]; ring
            rw [hfac, hxker t, mul_zero]
          rw [this, zero_mul]
      rw [h3zero, add_zero]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, gen, Sum.elim_inl,
                 Sum.elim_inr]
      congr 1
      · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I₁)),
                 Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => by rw [hu₁ t i j l]; ring
      · simp_rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset I₂)),
                 Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [hv₂ t i j l]; ring
    rw [hdecomp]
    exact Submodule.add_mem _
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl t, rfl⟩))
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr t, rfl⟩))
  have hM_range_le : Module.finrank K (LinearMap.range M) ≤ I₁.card + I₂.card := by
    calc Module.finrank K (LinearMap.range M)
        ≤ Module.finrank K (Submodule.span K (Set.range gen)) := Submodule.finrank_mono hM_range_le_span
      _ ≤ (Finset.univ.image gen).card := by
          have hset : Set.range gen = ↑(Finset.univ.image gen) := by simp
          rw [hset]; exact (finrank_span_le_card _).trans_eq (by simp)
      _ ≤ (Finset.univ : Finset (Sum I₁ I₂)).card := Finset.card_image_le
      _ = I₁.card + I₂.card := by simp
  omega

/-- Exact slice-rank characterization of nonvanishing diagonal tensors over any field `K`. -/
theorem sliceRank_diag_eq {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (d : I → K) (hd : ∀ i, d i ≠ 0) (r : ℕ) :
    HasSliceRankLe (diagTensor d) r ↔ Fintype.card I ≤ r :=
  ⟨tao_diagonal_sliceRank_ge d hd, fun hr => hasSliceRankLe_mono hr (hasSliceRankLe_card_left _)⟩

/-- The `W₃` tensor over `𝔽₂`. -/
def w3Tensor : Tensor3 (ZMod 2) (ZMod 2) (ZMod 2) (ZMod 2) :=
  fun a b c => if (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1)
               then 1 else 0

/-- The `m`-th tensor power `W₃^{⊗m}` over `𝔽₂`. -/
def w3TensorPow (m : ℕ) :
    Tensor3 (ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) :=
  fun a b c => ∏ i : Fin m, w3Tensor (a i) (b i) (c i)

/-- The `𝔽₂`-group-algebra zero-sum tensor `T_{𝔽₂^m}`: `T(x, y, z) = 1` iff `x + y + z = 0`. -/
def groupTensorF2Pow (m : ℕ) :
    Tensor3 (ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) :=
  fun x y z => if x + y + z = 0 then 1 else 0

lemma groupTensorF2_one_eq_w3_change (x y z : ZMod 2) :
    (if x + y + z = 0 then (1 : ZMod 2) else 0) =
      ∑ a : ZMod 2, ∑ b : ZMod 2, ∑ c : ZMod 2,
        (if a = 0 then (1 : ZMod 2) else 1 + x) *
        (if b = 0 then (1 : ZMod 2) else 1 + y) *
        (if c = 0 then (1 : ZMod 2) else 1 + z) *
        w3Tensor a b c := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

/-- Exact `𝔽₂` linear restriction `W₃^{⊗m} ≥_{𝔽₂} T_{𝔽₂^m}` (in fact an isomorphism). -/
theorem groupTensorF2Pow_isRestriction_w3Pow (m : ℕ) :
    IsRestriction (w3TensorPow m) (groupTensorF2Pow m) := by
  let L : (Fin m → ZMod 2) → (Fin m → ZMod 2) → ZMod 2 :=
    fun x a => ∏ i : Fin m, (if a i = 0 then (1 : ZMod 2) else 1 + x i)
  refine ⟨L, L, L, fun x y z => ?_⟩
  have hprod :
      groupTensorF2Pow m x y z = ∏ i : Fin m, (if x i + y i + z i = 0 then (1 : ZMod 2) else 0) := by
    unfold groupTensorF2Pow
    by_cases h : x + y + z = 0
    · rw [if_pos h]
      exact (Finset.prod_eq_one fun i _ => by
        have hi : x i + y i + z i = 0 := congrFun h i
        simp [hi]).symm
    · rw [if_neg h]
      have ⟨i, hi⟩ : ∃ i, x i + y i + z i ≠ 0 := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  rw [hprod]
  simp_rw [groupTensorF2_one_eq_w3_change]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [L, w3TensorPow, ← Finset.prod_mul_distrib]

private lemma card_small_subsets (m : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ m / 3)).card =
      ∑ w ∈ Finset.range (m / 3 + 1), Nat.choose m w := by
  have hEq :
      (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ m / 3)) =
        (Finset.range (m / 3 + 1)).biUnion
          (fun w => Finset.powersetCard w (Finset.univ : Finset (Fin m))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨S.card, Nat.lt_succ_of_le h, rfl⟩, fun ⟨w, hw, h⟩ => by omega⟩
  rw [hEq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun w _ => by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun S h1 h2 =>
      hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

private lemma zmod2_vec_eq_indicator {m : ℕ} {v : Fin m → ZMod 2} {S : Finset (Fin m)}
    (h : Finset.univ.filter (fun i => v i = 1) = S) :
    v = fun i => if i ∈ S then 1 else 0 := by
  ext i
  have hi : v i = 1 ↔ i ∈ S := by rw [← h]; simp
  by_cases hm : i ∈ S
  · simp [hm, hi.mpr hm]
  · simp only [hm, ↓reduceIte]
    have hne : v i ≠ 1 := fun h1 => hm (hi.mp h1)
    generalize v i = x at hne ⊢
    fin_cases x
    · rfl
    · exact absurd rfl hne

/-- Exact Hamming-weight slice-rank upper bound for `W₃^{⊗m}` over `𝔽₂`. -/
theorem sliceRank_W3_pow_le (m : ℕ) :
    HasSliceRankLe (w3TensorPow m) (3 * ∑ w ∈ Finset.range (m / 3 + 1), Nat.choose m w) := by
  let Small := Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ m / 3)
  let N := ∑ w ∈ Finset.range (m / 3 + 1), Nat.choose m w
  let e : Fin N ≃ Small :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact card_small_subsets m)).symm
  let supp : (Fin m → ZMod 2) → Finset (Fin m) := fun v => Finset.univ.filter (fun i => v i = 1)
  let ind : Finset (Fin m) → (Fin m → ZMod 2) := fun S i => if i ∈ S then 1 else 0
  let S₁ : Fin N → Tensor3 (ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) :=
    fun t a b c => (if supp a = (e t).1 then (1 : ZMod 2) else 0) * w3TensorPow m (ind (e t).1) b c
  let S₂ : Fin N → Tensor3 (ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) :=
    fun t a b c => (if supp b = (e t).1 then (1 : ZMod 2) else 0) *
      (if (supp a).card ≤ m / 3 then 0 else w3TensorPow m a (ind (e t).1) c)
  let S₃ : Fin N → Tensor3 (ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) (Fin m → ZMod 2) :=
    fun t a b c => (if supp c = (e t).1 then (1 : ZMod 2) else 0) *
      (if (supp a).card ≤ m / 3 ∨ (supp b).card ≤ m / 3 then 0 else w3TensorPow m a b (ind (e t).1))
  let eIdx : Fin (3 * N) ≃ Sum (Fin N) (Sum (Fin N) (Fin N)) :=
    (Fintype.equivFinOfCardEq (by simp; ring)).symm
  let Sfun := Sum.elim S₁ (Sum.elim S₂ S₃)
  refine ⟨fun idx => Sfun (eIdx idx), fun idx => ?_, fun a b c => ?_⟩
  · rcases h : eIdx idx with t | (t | t)
    · exact Or.inl ⟨fun a => if supp a = (e t).1 then 1 else 0,
        fun b c => w3TensorPow m (ind (e t).1) b c, fun _ _ _ => by simp [Sfun, h, S₁]⟩
    · exact Or.inr (Or.inl ⟨fun b => if supp b = (e t).1 then 1 else 0,
        fun a c => if (supp a).card ≤ m / 3 then 0 else w3TensorPow m a (ind (e t).1) c,
        fun _ _ _ => by simp [Sfun, h, S₂]⟩)
    · exact Or.inr (Or.inr ⟨fun c => if supp c = (e t).1 then 1 else 0,
        fun a b => if (supp a).card ≤ m / 3 ∨ (supp b).card ≤ m / 3 then 0
                   else w3TensorPow m a b (ind (e t).1),
        fun _ _ _ => by simp [Sfun, h, S₃]⟩)
  · rw [← Equiv.sum_comp eIdx.symm]
    simp only [Equiv.apply_symm_apply, Fintype.sum_sum_type, Sfun, Sum.elim_inl, Sum.elim_inr]
    have hsum_ind : ∀ (v : Fin m → ZMod 2) (F : (Fin m → ZMod 2) → ZMod 2),
        (∑ t : Fin N, (if supp v = (e t).1 then (1 : ZMod 2) else 0) * F (ind (e t).1)) =
          if (supp v).card ≤ m / 3 then F v else 0 := fun v F => by
      by_cases hle : (supp v).card ≤ m / 3
      · have hmem : supp v ∈ Small := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        rw [if_pos hle, Finset.sum_eq_single (e.symm ⟨supp v, hmem⟩)]
        · have hv : ind (supp v) = v := (zmod2_vec_eq_indicator rfl).symm
          simp [hv]
        · intro t _ ht
          have hne : supp v ≠ (e t).1 := fun heq => ht (e.injective (by ext1; simp [heq]))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hle]
        exact Finset.sum_eq_zero fun t _ => by
          simp [show supp v ≠ (e t).1 from fun heq => hle (heq ▸ (Finset.mem_filter.mp (e t).2).2)]
    simp only [S₁, S₂, S₃]
    rw [hsum_ind a (fun u => w3TensorPow m u b c),
        hsum_ind b (fun u => if (supp a).card ≤ m / 3 then 0 else w3TensorPow m a u c),
        hsum_ind c (fun u => if (supp a).card ≤ m / 3 ∨ (supp b).card ≤ m / 3 then 0 else w3TensorPow m a b u)]
    by_cases ha : (supp a).card ≤ m / 3
    · simp [ha]
    · by_cases hb : (supp b).card ≤ m / 3
      · simp [ha, hb]
      · by_cases hc : (supp c).card ≤ m / 3
        · simp [ha, hb, hc]
        · simp only [ha, hb, hc, ↓reduceIte, zero_add]
          by_cases hnz : w3TensorPow m a b c = 0
          · exact hnz
          · exfalso
            have hweight : (supp a).card + (supp b).card + (supp c).card = m := by
              simp only [supp, Finset.card_filter, ← Finset.sum_add_distrib]
              have h1 : ∀ i : Fin m,
                  (if a i = 1 then 1 else 0) + (if b i = 1 then 1 else 0) +
                    (if c i = 1 then 1 else 0) = 1 := fun i => by
                have hi : w3Tensor (a i) (b i) (c i) ≠ 0 := fun h0 =>
                  hnz (Finset.prod_eq_zero (Finset.mem_univ i) h0)
                generalize a i = x, b i = y, c i = z at hi
                fin_cases x <;> fin_cases y <;> fin_cases z <;>
                  (try exact absurd (by decide) hi) <;> decide
              simp [h1]
            omega

/-- Exact `𝔽₂` polynomial slice-rank bound for `T_{𝔽₂^m}`:
`sr_{𝔽₂}(T_{𝔽₂^m}) ≤ 3 * ∑_{w ≤ m/3} C(m, w)`. -/
theorem groupTensorF2Pow_sliceRank_le (m : ℕ) :
    HasSliceRankLe (groupTensorF2Pow m) (3 * ∑ w ∈ Finset.range (m / 3 + 1), Nat.choose m w) :=
  sliceRank_mono_restriction (groupTensorF2Pow_isRestriction_w3Pow m) (sliceRank_W3_pow_le m)

/-- Exact binomial-Chernoff bound at `x = 1/2`:
`3 * ∑_{w ≤ m/3} C(m, w) ≤ 3 * (3 / 2^{2/3})^m` for every `m : ℕ`. -/
theorem three_mul_binom_sum_le (m : ℕ) :
    (3 : ℝ) * (∑ w ∈ Finset.range (m / 3 + 1), (Nat.choose m w : ℝ)) ≤
      3 * ((3 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ m := by
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have h2_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have hbinom :
      ∑ w ∈ Finset.range (m + 1), (Nat.choose m w : ℝ) * (1 / 2 : ℝ) ^ w = (3 / 2 : ℝ) ^ m := by
    have h := add_pow (1 / 2 : ℝ) (1 : ℝ) m
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
    rw [h]; exact Finset.sum_congr rfl fun w _ => by ring
  have hsub :
      ∑ w ∈ Finset.range (m / 3 + 1), (Nat.choose m w : ℝ) * (1 / 2 : ℝ) ^ w ≤ (3 / 2 : ℝ) ^ m :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => by positivity)).trans hbinom.le
  have hterm :
      (1 / 2 : ℝ) ^ ((m : ℝ) / 3) * (∑ w ∈ Finset.range (m / 3 + 1), (Nat.choose m w : ℝ)) ≤
        ∑ w ∈ Finset.range (m / 3 + 1), (Nat.choose m w : ℝ) * (1 / 2 : ℝ) ^ w := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    have hw_le : w ≤ m / 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    have hw_real : (w : ℝ) ≤ (m : ℝ) / 3 := by
      have : (3 : ℝ) * (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 * w ≤ m)
      linarith
    have hpow : (1 / 2 : ℝ) ^ ((m : ℝ) / 3) ≤ (1 / 2 : ℝ) ^ w := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) w]
      exact Real.rpow_le_rpow_of_exponent_ge hhalf_pos (by norm_num) hw_real
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  have hbase : (2 : ℝ) ^ ((m : ℝ) / 3) * (3 / 2 : ℝ) ^ m =
      ((3 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ m := by
    have h2_mul : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) := by
      rw [← Real.rpow_add h2_pos]; norm_num
    have h2_step : (2 : ℝ) ^ ((1 : ℝ) / 3) * (3 / 2 : ℝ) = (3 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3) := by
      have hne : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h2_pos _)
      field_simp [hne]; linarith [h2_mul]
    rw [← h2_step, mul_pow]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) m, ← Real.rpow_mul h2_pos.le]
    congr 1; ring
  have hinv : (2 : ℝ) ^ ((m : ℝ) / 3) * (1 / 2 : ℝ) ^ ((m : ℝ) / 3) = 1 := by
    rw [← Real.mul_rpow h2_pos.le hhalf_pos.le]; norm_num
  have hmul := mul_le_mul_of_nonneg_left (hterm.trans hsub)
    (Real.rpow_nonneg h2_pos.le ((m : ℝ) / 3))
  rw [← mul_assoc, hinv, one_mul, hbase] at hmul
  linarith

/-! ### Section 3: Exact `𝔽₂²` Embedding, Behrend 1946 3-AP-Free Theorem,
    Master Universal Strong-USP Ceiling, & CKSU `ω` Lower Barrier -/

/-- Matrix multiplication tensor `MM_{⟨Q⟩}` over any `Zero`/`One` carrier and index type `Q`. -/
def mmTensor (K : Type*) [Zero K] [One K] (Q : Type*) [DecidableEq Q] :
    Tensor3 K (Q × Q) (Q × Q) (Q × Q) :=
  fun a b c => if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1 else 0

/-- Bijection between `Fin 3` and the three nonzero elements of `𝔽₂² = Fin 2 → ZMod 2`. -/
private def nzF2SqEquiv : Fin 3 ≃ {g : Fin 2 → ZMod 2 // g ≠ 0} where
  toFun
    | ⟨0, _⟩ => ⟨![1, 0], by decide⟩
    | ⟨1, _⟩ => ⟨![0, 1], by decide⟩
    | ⟨2, _⟩ => ⟨![1, 1], by decide⟩
  invFun g :=
    if g.1 0 = 1 ∧ g.1 1 = 0 then 0
    else if g.1 0 = 0 ∧ g.1 1 = 1 then 1
    else 2
  left_inv a := by fin_cases a <;> decide
  right_inv g := by
    rcases g with ⟨v, hv⟩
    have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    ext i
    rcases hz2 (v 0) with h0 | h0 <;> rcases hz2 (v 1) with h1 | h1
    · exfalso; apply hv; ext j; fin_cases j <;> simp [h0, h1]
    · fin_cases i <;> simp [h0, h1]
    · fin_cases i <;> simp [h0, h1]
    · fin_cases i <;> simp [h0, h1]

private lemma zmod2_vec_add_eq_zero_iff (u v : Fin 2 → ZMod 2) : u + v = 0 ↔ u = v := by
  constructor
  · intro h; ext i
    have hi : u i + v i = 0 := congrFun h i
    generalize u i = x, v i = y at hi ⊢
    fin_cases x <;> fin_cases y <;> (try rfl) <;> exact absurd hi (by decide)
  · rintro rfl; ext i; change u i + u i = 0; generalize u i = x; fin_cases x <;> decide

/-- Exact coordinate projection of ANY balanced local Strong USP `V : I → κ → Fin 3`
(with `|V⁻¹(t)| = m` for all rows and symbols `t`) into `T_{𝔽₂^{2|κ|}}`, producing
`I_{|I|} ⊠ MM_{⟨3^m⟩}` with zero off-diagonal blocks. -/
theorem balanced_local_susp_embeds_groupTensorF2 {I κ : Type*} [Fintype κ] [DecidableEq I]
    {m : ℕ} (V : I → κ → Fin 3)
    (hLoc : IsLocalStrongUSP V)
    (hBal : ∀ (a : I) (t : Fin 3), (Finset.univ.filter (fun j : κ => V a j = t)).card = m) :
    ∃ (fA fB fC : I × ((Fin m → Fin 3) × (Fin m → Fin 3)) → (Fin (2 * Fintype.card κ) → ZMod 2)),
      ∀ (a b c : I) (p q r : (Fin m → Fin 3) × (Fin m → Fin 3)),
        groupTensorF2Pow (2 * Fintype.card κ) (fA (a, p)) (fB (b, q)) (fC (c, r)) =
          if a = b ∧ b = c then mmTensor (ZMod 2) (Fin m → Fin 3) p q r else 0 := by
  classical
  let eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let eFlat : Fin 2 × Fin (Fintype.card κ) ≃ Fin (2 * Fintype.card κ) := finProdFinEquiv
  let ePos : ∀ (a : I) (t : Fin 3), {j : κ // V a j = t} ≃ Fin m := fun a t =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hBal a t)
  let nz := fun x : Fin 3 => (nzF2SqEquiv x).1
  let gA : I × ((Fin m → Fin 3) × (Fin m → Fin 3)) → κ → (Fin 2 → ZMod 2) := fun ⟨a, p⟩ j =>
    if h0 : V a j = 0 then 0
    else if h1 : V a j = 1 then nz (p.1 (ePos a 1 ⟨j, h1⟩))
    else nz (p.2 (ePos a 2 ⟨j, by generalize V a j = x at h0 h1 ⊢; fin_cases x <;> simp_all⟩))
  let gB : I × ((Fin m → Fin 3) × (Fin m → Fin 3)) → κ → (Fin 2 → ZMod 2) := fun ⟨b, q⟩ j =>
    if h1 : V b j = 1 then 0
    else if h2 : V b j = 2 then nz (q.1 (ePos b 2 ⟨j, h2⟩))
    else nz (q.2 (ePos b 0 ⟨j, by generalize V b j = x at h1 h2 ⊢; fin_cases x <;> simp_all⟩))
  let gC : I × ((Fin m → Fin 3) × (Fin m → Fin 3)) → κ → (Fin 2 → ZMod 2) := fun ⟨c, r⟩ j =>
    if h2 : V c j = 2 then 0
    else if h0 : V c j = 0 then nz (r.1 (ePos c 0 ⟨j, h0⟩))
    else nz (r.2 (ePos c 1 ⟨j, by generalize V c j = x at h2 h0 ⊢; fin_cases x <;> simp_all⟩))
  let flatten : (κ → (Fin 2 → ZMod 2)) → (Fin (2 * Fintype.card κ) → ZMod 2) :=
    fun g idx => g (eκ (eFlat.symm idx).2) (eFlat.symm idx).1
  have hflat_zero : ∀ u v w : κ → (Fin 2 → ZMod 2),
      flatten u + flatten v + flatten w = 0 ↔ ∀ j : κ, u j + v j + w j = 0 := fun u v w =>
    ⟨fun h j => funext fun b => by simpa [flatten] using congrFun h (eFlat (b, eκ.symm j)),
     fun h => funext fun idx => by simpa [flatten] using congrFun (h (eκ (eFlat.symm idx).2)) (eFlat.symm idx).1⟩
  have hgA0 : ∀ a p j, gA (a, p) j = 0 ↔ V a j = 0 := fun a p j => by
    dsimp [gA, nz]; split_ifs with h0 <;> simp [h0, (nzF2SqEquiv _).2]
  have hgB0 : ∀ b q j, gB (b, q) j = 0 ↔ V b j = 1 := fun b q j => by
    dsimp [gB, nz]; split_ifs with h1 <;> simp [h1, (nzF2SqEquiv _).2]
  have hgC0 : ∀ c r j, gC (c, r) j = 0 ↔ V c j = 2 := fun c r j => by
    dsimp [gC, nz]; split_ifs with h2 <;> simp [h2, (nzF2SqEquiv _).2]
  have hsum_case : ∀ a p q r j,
      (∀ h0 : V a j = 0, gA (a, p) j + gB (a, q) j + gC (a, r) j = 0 ↔
        q.2 (ePos a 0 ⟨j, h0⟩) = r.1 (ePos a 0 ⟨j, h0⟩)) ∧
      (∀ h1 : V a j = 1, gA (a, p) j + gB (a, q) j + gC (a, r) j = 0 ↔
        p.1 (ePos a 1 ⟨j, h1⟩) = r.2 (ePos a 1 ⟨j, h1⟩)) ∧
      (∀ h2 : V a j = 2, gA (a, p) j + gB (a, q) j + gC (a, r) j = 0 ↔
        p.2 (ePos a 2 ⟨j, h2⟩) = q.1 (ePos a 2 ⟨j, h2⟩)) := fun a p q r j =>
    ⟨fun h0 => by simp [gA, gB, gC, h0, zmod2_vec_add_eq_zero_iff, nz, Subtype.val_inj],
     fun h1 => by simp [gA, gB, gC, h1, zmod2_vec_add_eq_zero_iff, nz, Subtype.val_inj],
     fun h2 => by simp [gA, gB, gC, h2, zmod2_vec_add_eq_zero_iff, nz, Subtype.val_inj]⟩
  refine ⟨fun x => flatten (gA x), fun y => flatten (gB y), fun z => flatten (gC z),
    fun a b c p q r => ?_⟩
  unfold groupTensorF2Pow; dsimp only
  rw [if_congr (hflat_zero (gA (a, p)) (gB (b, q)) (gC (c, r))) rfl rfl]
  by_cases hdiag : a = b ∧ b = c
  · rcases hdiag with ⟨rfl, rfl⟩
    conv_rhs => rw [if_pos ⟨rfl, rfl⟩]
    unfold mmTensor
    have hiff : (∀ j : κ, gA (a, p) j + gB (a, q) j + gC (a, r) j = 0) ↔
        (p.2 = q.1 ∧ q.2 = r.1 ∧ r.2 = p.1) := by
      constructor
      · intro hall
        refine ⟨funext fun idx => ?_, funext fun idx => ?_, funext fun idx => ?_⟩
        · let s := (ePos a 2).symm idx
          simpa [s] using ((hsum_case a p q r s.1).2.2 s.2).mp (hall s.1)
        · let s := (ePos a 0).symm idx
          simpa [s] using ((hsum_case a p q r s.1).1 s.2).mp (hall s.1)
        · let s := (ePos a 1).symm idx
          simpa [s] using (((hsum_case a p q r s.1).2.1 s.2).mp (hall s.1)).symm
      · rintro ⟨hpq, hqr, hrp⟩ j
        have hv : V a j = 0 ∨ V a j = 1 ∨ V a j = 2 := by generalize V a j = x; fin_cases x <;> simp
        rcases hv with h0 | h1 | h2
        · exact ((hsum_case a p q r j).1 h0).mpr (by rw [hqr])
        · exact ((hsum_case a p q r j).2.1 h1).mpr (by rw [hrp])
        · exact ((hsum_case a p q r j).2.2 h2).mpr (by rw [hpq])
    by_cases hc : p.2 = q.1 ∧ q.2 = r.1 ∧ r.2 = p.1
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (mt hiff.mp hc), if_neg hc]
  · rw [if_neg hdiag, if_neg]
    intro hall; apply hdiag; apply hLoc a b c; intro j hex
    have hj := hall j
    rcases hex with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [(hgA0 a p j).mpr h0, (hgB0 b q j).mpr h1, zero_add, zero_add] at hj
      exact h2 ((hgC0 c r j).mp hj)
    · rw [(hgA0 a p j).mpr h0, (hgC0 c r j).mpr h2, zero_add, add_zero] at hj
      exact h1 ((hgB0 b q j).mp hj)
    · rw [(hgB0 b q j).mpr h1, (hgC0 c r j).mpr h2, add_zero, add_zero] at hj
      exact h0 ((hgA0 a p j).mp hj)

/-- A set of natural numbers is 3-AP-free if `b₁ + b₂ = 2 * b₃` implies `b₁ = b₂ = b₃`. -/
def IsThreeAPFree (B : Finset ℕ) : Prop :=
  ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B, b₁ + b₂ = 2 * b₃ → b₁ = b₂ ∧ b₂ = b₃

/-- Behrend coordinate restriction: any 3-AP-free set `B ⊆ [0, m)` with `3 * m ≤ Q`
restricts `MM_{⟨Q⟩}` to the diagonal tensor `I_{m |B|}` over every ring/field `K`. -/
theorem behrend_coordinate_restriction {K : Type*} [Zero K] [One K]
    {Q m : ℕ} {B : Finset ℕ} (hm : 3 * m ≤ Q)
    (hB_lt : ∀ b ∈ B, b < m) (hB_ap : IsThreeAPFree B) :
    ∃ (fA fB fC : Fin m × B → Fin Q × Fin Q),
      ∀ u v w : Fin m × B,
        mmTensor K (Fin Q) (fA u) (fB v) (fC w) = diagTensor (fun _ : Fin m × B => (1 : K)) u v w := by
  let fA : Fin m × B → Fin Q × Fin Q := fun ⟨x, b⟩ =>
    (⟨x.1, by omega⟩, ⟨x.1 + b.1, by have := hB_lt b.1 b.2; omega⟩)
  let fB : Fin m × B → Fin Q × Fin Q := fun ⟨x, b⟩ =>
    (⟨x.1 + b.1, by have := hB_lt b.1 b.2; omega⟩,
     ⟨x.1 + 2 * b.1, by have := hB_lt b.1 b.2; omega⟩)
  let fC : Fin m × B → Fin Q × Fin Q := fun ⟨x, b⟩ =>
    (⟨x.1 + 2 * b.1, by have := hB_lt b.1 b.2; omega⟩, ⟨x.1, by omega⟩)
  refine ⟨fA, fB, fC, fun ⟨x₁, b₁⟩ ⟨x₂, b₂⟩ ⟨x₃, b₃⟩ => ?_⟩
  unfold mmTensor diagTensor
  have hiff :
      ((fA (x₁, b₁)).2 = (fB (x₂, b₂)).1 ∧
       (fB (x₂, b₂)).2 = (fC (x₃, b₃)).1 ∧
       (fC (x₃, b₃)).2 = (fA (x₁, b₁)).1) ↔
      ((x₁, b₁) = (x₂, b₂) ∧ (x₂, b₂) = (x₃, b₃)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      dsimp [fA, fB, fC] at h1 h2 h3
      have e1 : x₁.1 + b₁.1 = x₂.1 + b₂.1 := by simpa using congrArg Fin.val h1
      have e2 : x₂.1 + 2 * b₂.1 = x₃.1 + 2 * b₃.1 := by simpa using congrArg Fin.val h2
      have e3 : x₃.1 = x₁.1 := by simpa using congrArg Fin.val h3
      have ⟨hb12, hb23⟩ := hB_ap b₁.1 b₁.2 b₂.1 b₂.2 b₃.1 b₃.2 (by omega)
      have hx12 : x₁ = x₂ := Fin.ext (by omega)
      have hx23 : x₂ = x₃ := Fin.ext (by omega)
      exact ⟨Prod.ext hx12 (Subtype.ext hb12), Prod.ext hx23 (Subtype.ext hb23)⟩
    · rintro ⟨h12, h23⟩
      rcases Prod.mk.inj h12 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h23 with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
  by_cases h : (x₁, b₁) = (x₂, b₂) ∧ (x₂, b₂) = (x₃, b₃)
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (mt hiff.mp h), if_neg h]

private def baseEval (B : ℕ) {d : ℕ} (v : Fin d → ℕ) : ℕ := ∑ i : Fin d, v i * B ^ i.1

private lemma baseEval_succ (B : ℕ) {d : ℕ} (v : Fin (d + 1) → ℕ) :
    baseEval B v = v 0 + B * baseEval B (fun i => v i.succ) := by
  unfold baseEval
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

private lemma baseEval_lt (B : ℕ) :
    ∀ {d : ℕ} (v : Fin d → ℕ), (∀ i, v i < B) → baseEval B v < B ^ d
  | 0, _, _ => by simp [baseEval]
  | d + 1, v, hv => by
    rw [baseEval_succ, pow_succ']
    have hrec := baseEval_lt B (fun i => v i.succ) (fun i => hv i.succ)
    have h0 := hv 0
    have : B * baseEval B (fun i => v i.succ) + B ≤ B * B ^ d := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left B hrec
    omega

private lemma baseEval_eq_iff (B : ℕ) :
    ∀ {d : ℕ} (u v : Fin d → ℕ), (∀ i, u i < B) → (∀ i, v i < B) →
      baseEval B u = baseEval B v → u = v
  | 0, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | d + 1, u, v, hu, hv, hEq => by
    rw [baseEval_succ, baseEval_succ] at hEq
    have h0 : u 0 = v 0 := by
      have := congrArg (· % B) hEq
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
           Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at this
    have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hu 0)
    have htailEq : baseEval B (fun i => u i.succ) = baseEval B (fun i => v i.succ) := by
      have := congrArg (· / B) hEq
      rwa [Nat.add_mul_div_left _ _ hBpos, Nat.add_mul_div_left _ _ hBpos,
           Nat.div_eq_of_lt (hu 0), Nat.div_eq_of_lt (hv 0), zero_add, zero_add] at this
    have htail := baseEval_eq_iff B _ _ (fun i => hu i.succ) (fun i => hv i.succ) htailEq
    exact funext fun i => Fin.cases h0 (fun j => congrFun htail j) i

/-- Behrend's 1946 sphere-shell construction: for every `d ≥ 1` and `L ≥ 1`, there exists a
3-AP-free subset `B ⊆ [0, (2L)^d)` satisfying `(d * L^2) * |B| ≥ L^d`. -/
theorem behrend_3ap_free {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    ∃ B : Finset ℕ,
      (∀ b ∈ B, b < (2 * L) ^ d) ∧
      IsThreeAPFree B ∧
      L ^ d ≤ (d * L ^ 2) * B.card := by
  let sqNorm : (Fin d → Fin L) → ℕ := fun v => ∑ i : Fin d, (v i).1 ^ 2
  have hsq_lt : ∀ v : Fin d → Fin L, sqNorm v < d * L ^ 2 := fun v => by
    have hle : sqNorm v ≤ ∑ _i : Fin d, (L - 1) ^ 2 :=
      Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (by omega) 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    exact lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (by norm_num)) (by omega))
  have hsum_fibers :
      ∑ r ∈ Finset.range (d * L ^ 2),
        (Finset.univ.filter (fun v : Fin d → Fin L => sqNorm v = r)).card = L ^ d := by
    rw [← Finset.card_biUnion]
    · have hunion : (Finset.range (d * L ^ 2)).biUnion
          (fun r => Finset.univ.filter (fun v : Fin d → Fin L => sqNorm v = r)) = Finset.univ := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]; exact ⟨sqNorm v, hsq_lt v, rfl⟩
      rw [hunion, Finset.card_univ, Fintype.card_pi_const, Fintype.card_fin]
    · exact fun r₁ _ r₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have ⟨r₀, _, hr₀⟩ :
      ∃ r ∈ Finset.range (d * L ^ 2),
        L ^ d ≤ (d * L ^ 2) * (Finset.univ.filter (fun v : Fin d → Fin L => sqNorm v = r)).card := by
    by_contra hall; push Not at hall
    have h1 := Finset.sum_lt_sum_of_nonempty
      ⟨0, Finset.mem_range.mpr (by nlinarith)⟩ hall
    rw [← Finset.mul_sum, hsum_fibers, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    exact lt_irrefl _ h1
  let F := Finset.univ.filter (fun v : Fin d → Fin L => sqNorm v = r₀)
  let enc : (Fin d → Fin L) → ℕ := fun v => baseEval (2 * L) (fun i => (v i).1)
  have henc_inj : Function.Injective enc := fun u v h =>
    funext fun i => Fin.ext (congrFun (baseEval_eq_iff (2 * L) _ _
      (fun j => by omega) (fun j => by omega) h) i)
  refine ⟨F.image enc, ?_, ?_, by rw [Finset.card_image_of_injective F henc_inj]; exact hr₀⟩
  · intro b hb; rcases Finset.mem_image.mp hb with ⟨v, _, rfl⟩
    exact baseEval_lt (2 * L) _ (fun i => by omega)
  · intro b₁ hb₁ b₂ hb₂ b₃ hb₃ hap
    rcases Finset.mem_image.mp hb₁ with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hb₂ with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hb₃ with ⟨w, hw, rfl⟩
    have hsum_enc : enc u + enc v = baseEval (2 * L) (fun i => (u i).1 + (v i).1) := by
      unfold enc baseEval; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2_enc : 2 * enc w = baseEval (2 * L) (fun i => 2 * (w i).1) := by
      unfold enc baseEval; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_enc, h2_enc] at hap
    have hcoord := baseEval_eq_iff (2 * L) _ _
      (fun i => by have := (u i).2; have := (v i).2; omega)
      (fun i => by have := (w i).2; omega) hap
    have hdiff_zero : ∑ i : Fin d, ((u i).1 - (v i).1 : ℤ) ^ 2 = 0 := by
      have hid : ∀ i : Fin d, ((u i).1 - (v i).1 : ℤ) ^ 2 =
          2 * ((u i).1 : ℤ) ^ 2 + 2 * ((v i).1 : ℤ) ^ 2 - 4 * ((w i).1 : ℤ) ^ 2 := fun i => by
        have hi : ((u i).1 : ℤ) + ((v i).1 : ℤ) = 2 * ((w i).1 : ℤ) := by
          exact_mod_cast congrFun hcoord i
        nlinarith
      simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hruZ : (∑ i : Fin d, ((u i).1 : ℤ) ^ 2) = (r₀ : ℤ) := by
        exact_mod_cast (Finset.mem_filter.mp hu).2
      have hrvZ : (∑ i : Fin d, ((v i).1 : ℤ) ^ 2) = (r₀ : ℤ) := by
        exact_mod_cast (Finset.mem_filter.mp hv).2
      have hrwZ : (∑ i : Fin d, ((w i).1 : ℤ) ^ 2) = (r₀ : ℤ) := by
        exact_mod_cast (Finset.mem_filter.mp hw).2
      rw [hruZ, hrvZ, hrwZ]; ring
    have huv : u = v := funext fun i => Fin.ext (by
      have hle : ((u i).1 - (v i).1 : ℤ) ^ 2 ≤ 0 := by
        rw [← hdiff_zero]
        exact Finset.single_le_sum (f := fun j : Fin d => ((u j).1 - (v j).1 : ℤ) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq : ((u i).1 - (v i).1 : ℤ) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      have := sq_eq_zero_iff.mp hsq; omega)
    have hvw : v = w := funext fun i => Fin.ext (by
      have hi := congrFun hcoord i; rw [huv] at hi; omega)
    rw [huv, hvw]; exact ⟨rfl, rfl⟩

/-- Elementary limit elimination: `X^n ≤ C * Y^n` for all `n ≥ 2` (`Y > 0`) implies `X ≤ Y`. -/
private lemma le_of_pow_le_const_mul_pow {X Y C : ℝ} (hY : 0 < Y)
    (h : ∀ n : ℕ, 2 ≤ n → X ^ n ≤ C * Y ^ n) : X ≤ Y := by
  by_contra hlt; push Not at hlt
  set δ : ℝ := X / Y - 1
  have hδ : 0 < δ := by have : 1 < X / Y := (one_lt_div hY).mpr hlt; linarith
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast; rw [pow_succ]
      have := mul_le_mul_of_nonneg_right ih (by linarith : (0 : ℝ) ≤ 1 + δ)
      nlinarith [sq_nonneg δ, Nat.cast_nonneg (α := ℝ) n]
  let n : ℕ := max 2 (Nat.ceil (max 0 C / δ) + 1)
  have hbound : (1 + δ) ^ n ≤ C := by
    rw [show 1 + δ = X / Y by simp [δ], div_pow]
    exact (div_le_iff₀ (pow_pos hY n)).mpr (h n (le_max_left _ _))
  have hceil : max 0 C ≤ (Nat.ceil (max 0 C / δ) : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hn_ge : (Nat.ceil (max 0 C / δ) : ℝ) + 1 ≤ (n : ℝ) := by
    exact_mod_cast le_max_right 2 (Nat.ceil (max 0 C / δ) + 1)
  have hC : C ≤ max 0 C := le_max_right _ _
  nlinarith [hbern n]

private lemma isStrongUSP_width_zero_le_one {s : ℕ} {U : Fin s → Fin 0 → Fin 3}
    (hU : IsStrongUSP U) : s ≤ 1 := by
  by_contra h
  let a : Fin s := ⟨0, by omega⟩
  let b : Fin s := ⟨1, by omega⟩
  have hab : a ≠ b := fun heq => by simpa [a, b] using congrArg Fin.val heq
  have h1 := (hU (Equiv.swap a b) 1 (fun _ j => Fin.elim0 j)).1
  have hba : Equiv.swap a b a = a := by rw [h1]; rfl
  rw [Equiv.swap_apply_left] at hba; exact hab hba.symm

/-- Exact finite-`N` slice-rank inequality combining `powSymmPermLift`, `𝔽₂²` embedding,
Behrend's coordinate restriction, Tao's Diagonal Lemma, and the `𝔽₂` Chernoff bound. -/
private theorem strong_usp_finite_N_bound {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) (N m : ℕ) {B : Finset ℕ}
    (hm : 3 * m ≤ 3 ^ (s * k * N)) (hB_lt : ∀ b ∈ B, b < m) (hB_ap : IsThreeAPFree B) :
    ((s.factorial : ℝ) ^ (3 * N)) * (m : ℝ) * (B.card : ℝ) ≤
      3 * ((3 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (6 * s * k * N) := by
  classical
  rcases balanced_local_susp_embeds_groupTensorF2 (powSymmPermLift U N)
    (powSymmPermLift_isLocalStrongUSP hU N) (powSymmPermLift_symbol_count U N) with ⟨fA, fB, fC, hEmb⟩
  let eQ : Fin (3 ^ (s * k * N)) ≃ (Fin (s * k * N) → Fin 3) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  rcases behrend_coordinate_restriction (K := ZMod 2) hm hB_lt hB_ap with ⟨gA, gB, gC, hBeh⟩
  let I := Fin N → Equiv.Perm (Fin s) × Equiv.Perm (Fin s) × Equiv.Perm (Fin s)
  let κ := Fin N × Fin 3 × Fin s × Fin k
  let hA : I × (Fin m × B) → (Fin (2 * Fintype.card κ) → ZMod 2) :=
    fun ⟨a, x⟩ => fA (a, (eQ (gA x).1, eQ (gA x).2))
  let hB : I × (Fin m × B) → (Fin (2 * Fintype.card κ) → ZMod 2) :=
    fun ⟨b, y⟩ => fB (b, (eQ (gB y).1, eQ (gB y).2))
  let hC : I × (Fin m × B) → (Fin (2 * Fintype.card κ) → ZMod 2) :=
    fun ⟨c, z⟩ => fC (c, (eQ (gC z).1, eQ (gC z).2))
  have hPull : ∀ u v w : I × (Fin m × B),
      diagTensor (fun _ : I × (Fin m × B) => (1 : ZMod 2)) u v w =
        groupTensorF2Pow (2 * Fintype.card κ) (hA u) (hB v) (hC w) := by
    intro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    rw [hEmb]
    by_cases habc : a = b ∧ b = c
    · rcases habc with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      have hMM : mmTensor (ZMod 2) (Fin (s * k * N) → Fin 3)
          (eQ (gA x).1, eQ (gA x).2) (eQ (gB y).1, eQ (gB y).2) (eQ (gC z).1, eQ (gC z).2) =
          mmTensor (ZMod 2) (Fin (3 ^ (s * k * N))) (gA x) (gB y) (gC z) := by
        unfold mmTensor; simp only [eQ.injective.eq_iff]
      rw [hMM, hBeh]; unfold diagTensor; simp
    · rw [if_neg habc]; unfold diagTensor
      rw [if_neg (fun h => habc ⟨congrArg Prod.fst h.1, congrArg Prod.fst h.2⟩)]
  have hTao := tao_diagonal_sliceRank_ge (fun _ : I × (Fin m × B) => (1 : ZMod 2))
    (fun _ => one_ne_zero)
    (sliceRank_mono_pullback hA hB hC hPull (groupTensorF2Pow_sliceRank_le (2 * Fintype.card κ)))
  have hκcard : 2 * Fintype.card κ = 6 * s * k * N := by
    simp only [κ, Fintype.card_prod, Fintype.card_fin]; ring
  have hIcard : Fintype.card (I × (Fin m × B)) = s.factorial ^ (3 * N) * m * B.card := by
    simp only [I, Fintype.card_prod, Fintype.card_pi, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_coe, Finset.prod_const, Finset.card_univ]
    rw [show s.factorial * (s.factorial * s.factorial) = s.factorial ^ 3 by ring, ← pow_mul, mul_assoc]
  rw [hIcard, hκcard] at hTao
  exact (show ((s.factorial : ℝ) ^ (3 * N)) * (m : ℝ) * (B.card : ℝ) ≤
    (3 : ℝ) * ∑ w ∈ Finset.range (6 * s * k * N / 3 + 1), (Nat.choose (6 * s * k * N) w : ℝ)
    by exact_mod_cast hTao).trans (three_mul_binom_sum_le (6 * s * k * N))

/-- Master rational-power form of the Universal Strong-USP Capacity Ceiling:
`(s!)^3 ≤ ((3/2)^4)^(s * k)` for EVERY Strong USP `U` (tight or non-tight, all `s, k`). -/
theorem strong_usp_factorial_cube_bound {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) :
    ((s.factorial : ℝ) ^ 3) ≤ ((3 / 2 : ℝ) ^ 4) ^ (s * k) := by
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hk : k = 0
  · subst hk
    have : s = 1 := by have := isStrongUSP_width_zero_le_one hU; omega
    subst this; simp
  have hsk_pos : 1 ≤ s * k := Nat.mul_pos (Nat.pos_of_ne_zero hs) (Nat.pos_of_ne_zero hk)
  let Rbase : ℝ := ((3 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (6 * s * k)
  have hRbase_pos : 0 < Rbase := by positivity
  have hL_step : ∀ {d t : ℕ}, 1 ≤ d → 2 ≤ t →
      ((s.factorial : ℝ) ^ (3 * d) * (3 : ℝ) ^ (s * k * (2 * d - 2))) ^ t ≤
        (3 * (d : ℝ) * (12 : ℝ) ^ (2 * d - 2)) * (Rbase ^ d) ^ t := fun {d t} hd ht => by
    let a : ℕ := 3 ^ (s * k * t)
    have ha_ge : 9 ≤ a := (show 9 = 3 ^ 2 by norm_num).trans_le (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    let L : ℕ := a / 6
    have hL1 : 1 ≤ L := by omega
    have hm_le_Q : 3 * (2 * L) ^ d ≤ 3 ^ (s * k * (d * t)) := calc
      3 * (2 * L) ^ d ≤ 3 ^ d * (2 * L) ^ d :=
        Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) hd)
      _ = (6 * L) ^ d := by rw [← mul_pow]; ring_nf
      _ ≤ a ^ d := Nat.pow_le_pow_left (Nat.mul_div_le a 6) d
      _ = 3 ^ (s * k * (d * t)) := by dsimp [a]; rw [← pow_mul]; congr 1; ring
    rcases behrend_3ap_free hd hL1 with ⟨B, hB_lt, hB_ap, hB_card⟩
    have hN := strong_usp_finite_N_bound hU (d * t) ((2 * L) ^ d) hm_le_Q hB_lt hB_ap
    have hB_real : (L : ℝ) ^ d ≤ (d : ℝ) * (L : ℝ) ^ 2 * (B.card : ℝ) := by exact_mod_cast hB_card
    have h1 : ((s.factorial : ℝ) ^ (3 * (d * t))) * (2 : ℝ) ^ d * (L : ℝ) ^ (2 * d) ≤
        (d : ℝ) * (L : ℝ) ^ 2 * (3 * ((3 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (6 * s * k * (d * t))) := by
      have h2L : (((2 * L) ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d * (L : ℝ) ^ d := by push_cast; rw [mul_pow]
      have h1a : ((s.factorial : ℝ) ^ (3 * (d * t))) * (2 : ℝ) ^ d * (L : ℝ) ^ (2 * d) ≤
          (d : ℝ) * (L : ℝ) ^ 2 * (((s.factorial : ℝ) ^ (3 * (d * t))) * (((2 * L) ^ d : ℕ) : ℝ) * (B.card : ℝ)) := by
        rw [h2L, show (L : ℝ) ^ (2 * d) = (L : ℝ) ^ d * (L : ℝ) ^ d by rw [two_mul, pow_add]]
        have := mul_le_mul_of_nonneg_left hB_real (show 0 ≤ ((s.factorial : ℝ) ^ (3 * (d * t))) * (2 : ℝ) ^ d * (L : ℝ) ^ d by positivity)
        linarith
      exact h1a.trans (mul_le_mul_of_nonneg_left hN (by positivity))
    have h3 : ((s.factorial : ℝ) ^ (3 * (d * t))) * (L : ℝ) ^ (2 * d - 2) ≤
        3 * (d : ℝ) * ((3 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (6 * s * k * (d * t)) := by
      rw [show (L : ℝ) ^ (2 * d) = (L : ℝ) ^ 2 * (L : ℝ) ^ (2 * d - 2) by rw [← pow_add, show 2 + (2 * d - 2) = 2 * d by omega]] at h1
      have hdrop := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := d))
        (show 0 ≤ ((s.factorial : ℝ) ^ (3 * (d * t))) * ((L : ℝ) ^ 2 * (L : ℝ) ^ (2 * d - 2)) by positivity)
      exact le_of_mul_le_mul_left (by linarith) (by exact_mod_cast (by nlinarith : 0 < L ^ 2) : (0 : ℝ) < (L : ℝ) ^ 2)
    have ha_pow : ((a : ℝ) ^ (2 * d - 2)) ≤ (12 : ℝ) ^ (2 * d - 2) * (L : ℝ) ^ (2 * d - 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : a ≤ 12 * L)) _
    have hlhs : ((s.factorial : ℝ) ^ (3 * d) * (3 : ℝ) ^ (s * k * (2 * d - 2))) ^ t =
        ((s.factorial : ℝ) ^ (3 * (d * t))) * (a : ℝ) ^ (2 * d - 2) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, show (a : ℝ) = (3 : ℝ) ^ (s * k * t) by dsimp [a]; push_cast; rfl, ← pow_mul]
      congr 1 <;> (congr 1; ring)
    have hrhs : (Rbase ^ d) ^ t = ((3 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (6 * s * k * (d * t)) := by
      dsimp [Rbase]; rw [← pow_mul, ← pow_mul, mul_assoc]
    rw [hlhs, hrhs]
    have h4 := mul_le_mul_of_nonneg_left ha_pow (show (0 : ℝ) ≤ (s.factorial : ℝ) ^ (3 * (d * t)) by positivity)
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ (12 : ℝ) ^ (2 * d - 2) by positivity)
    linarith
  have hfixed_d : ∀ d : ℕ, 1 ≤ d →
      ((s.factorial : ℝ) ^ 3 * (3 : ℝ) ^ (2 * s * k)) ^ d ≤ (3 : ℝ) ^ (2 * s * k) * Rbase ^ d := fun d hd => by
    have hmul3 := mul_le_mul_of_nonneg_left
      (le_of_pow_le_const_mul_pow (pow_pos hRbase_pos d) (fun t ht => hL_step hd ht))
      (show (0 : ℝ) ≤ (3 : ℝ) ^ (2 * s * k) by positivity)
    have hexp : 2 * s * k + s * k * (2 * d - 2) = 2 * s * k * d := by
      have h2d : 2 ≤ 2 * d := by omega
      zify [h2d]; ring
    have hlhs_d : (3 : ℝ) ^ (2 * s * k) * ((s.factorial : ℝ) ^ (3 * d) * (3 : ℝ) ^ (s * k * (2 * d - 2))) =
        ((s.factorial : ℝ) ^ 3 * (3 : ℝ) ^ (2 * s * k)) ^ d := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      calc (3 : ℝ) ^ (2 * s * k) * ((s.factorial : ℝ) ^ (3 * d) * (3 : ℝ) ^ (s * k * (2 * d - 2)))
          = (s.factorial : ℝ) ^ (3 * d) * ((3 : ℝ) ^ (2 * s * k) * (3 : ℝ) ^ (s * k * (2 * d - 2))) := by ring
        _ = (s.factorial : ℝ) ^ (3 * d) * (3 : ℝ) ^ (2 * s * k * d) := by rw [← pow_add, hexp]
    rwa [hlhs_d] at hmul3
  have hlim_d := le_of_pow_le_const_mul_pow hRbase_pos (fun d hd => hfixed_d d (by omega))
  have hRbase_eq : Rbase = (3 : ℝ) ^ (2 * s * k) * ((3 / 2 : ℝ) ^ 4) ^ (s * k) := by
    have hpow6 : ((3 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (6 : ℕ) = (3 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 4 := by
      rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((2 : ℝ) / 3)) 6,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    dsimp [Rbase]
    rw [show 6 * s * k = 6 * (s * k) by ring, pow_mul, hpow6, mul_pow, ← pow_mul,
        show 2 * (s * k) = 2 * s * k by ring]
  rw [hRbase_eq] at hlim_d
  exact le_of_mul_le_mul_right (by linarith) (show (0 : ℝ) < (3 : ℝ) ^ (2 * s * k) by positivity)

/-- Master Universal Strong-USP Capacity Bound (Theorem 3.3, part 1):
`(s! : ℝ) ≤ (3/2)^((4/3) * s * k)` for EVERY Strong USP `U : Fin s → Fin k → Fin 3`. -/
theorem strong_usp_factorial_bound {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) :
    (s.factorial : ℝ) ≤ (3 / 2 : ℝ) ^ (((4 : ℝ) / 3) * (s * k : ℝ)) := by
  have hcube := strong_usp_factorial_cube_bound hU
  have h32 : (0 : ℝ) ≤ 3 / 2 := by norm_num
  have hrhs_cube :
      (((3 / 2 : ℝ) ^ (((4 : ℝ) / 3) * (s * k : ℝ))) ^ (3 : ℕ)) = ((3 / 2 : ℝ) ^ 4) ^ (s * k) := by
    rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ _) 3, ← Real.rpow_mul h32,
        show (((4 : ℝ) / 3) * ((s : ℝ) * (k : ℝ))) * (3 : ℕ) = ((4 * (s * k) : ℕ) : ℝ) by
          push_cast; ring,
        Real.rpow_natCast, pow_mul]
  rw [← hrhs_cube] at hcube
  by_contra hlt; push Not at hlt
  linarith [pow_lt_pow_left₀ hlt (Real.rpow_nonneg h32 _) (by norm_num : 3 ≠ 0)]

/-- Effective capacity form: `(s!)^{1/(sk)} ≤ (3/2)^{4/3}` for every Strong USP with `s, k ≥ 1`. -/
theorem strong_usp_effective_capacity_le {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (s.factorial : ℝ) ^ (1 / ((s * k : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) ^ ((4 : ℝ) / 3) := by
  have hsk_pos : (0 : ℝ) < ((s * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) (strong_usp_factorial_bound hU)
    (show (0 : ℝ) ≤ 1 / ((s * k : ℕ) : ℝ) by positivity)
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h1
  have hexp : ((4 : ℝ) / 3) * ((s : ℝ) * (k : ℝ)) * (1 / ((s * k : ℕ) : ℝ)) = (4 : ℝ) / 3 := by
    have hne : ((s * k : ℕ) : ℝ) ≠ 0 := ne_of_gt hsk_pos
    push_cast at hne ⊢; field_simp [hne]
  rwa [hexp] at h1

/-- Explicit finite-`k` exponential upper bound (Theorem 3.3, part 2):
`|U| < exp(1) * (3/2)^((4/3) * k)` for EVERY Strong USP `U : Fin s → Fin k → Fin 3`. -/
theorem strong_usp_card_lt_exp_three_halves {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) :
    (s : ℝ) < Real.exp 1 * (3 / 2 : ℝ) ^ (((4 : ℝ) / 3) * (k : ℝ)) := by
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  by_cases hs : s = 0
  · subst hs; simpa using mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos h32 (((4 : ℝ) / 3) * k))
  have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
  have htaylor : (s : ℝ) ^ s / (s.factorial : ℝ) < Real.exp (s : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg s) (s + 2)
    have hsub : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (s + 2) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (s : ℝ) ^ i / (i.factorial : ℝ))
      hsub (fun i _ _ => div_nonneg (pow_nonneg (Nat.cast_nonneg s) i) (Nat.cast_nonneg _))
    rw [Finset.sum_pair (by omega)] at hpair
    have hnext_pos : (0 : ℝ) < (s : ℝ) ^ (s + 1) / ((s + 1).factorial : ℝ) := by positivity
    linarith
  have hfac_gt : ((s : ℝ) / Real.exp 1) ^ s < (s.factorial : ℝ) := by
    rw [show Real.exp (s : ℝ) = (Real.exp 1) ^ s by rw [← Real.exp_nat_mul, mul_one]] at htaylor
    have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    rw [div_pow, div_lt_iff₀ (pow_pos (Real.exp_pos 1) s)]
    linarith [(div_lt_iff₀ hfac_pos).mp htaylor]
  have hfac_le : (s.factorial : ℝ) ≤ ((3 / 2 : ℝ) ^ (((4 : ℝ) / 3) * (k : ℝ))) ^ s := by
    have h := strong_usp_factorial_bound hU
    rw [← Real.rpow_natCast ((3 / 2 : ℝ) ^ _) s, ← Real.rpow_mul h32.le]
    convert h using 2; ring
  have hbase_lt : (s : ℝ) / Real.exp 1 < (3 / 2 : ℝ) ^ (((4 : ℝ) / 3) * (k : ℝ)) := by
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (Real.rpow_nonneg h32.le _) hge s]
  exact ((div_lt_iff₀ (Real.exp_pos 1)).mp hbase_lt).trans_eq (mul_comm _ _)

/-- CKSU matrix multiplication exponent formula `3 log(m / C) / log(m - 1)`. -/
noncomputable def cksuOmega (C : ℝ) (m : ℕ) : ℝ :=
  3 * Real.log ((m : ℝ) / C) / Real.log ((m : ℝ) - 1)

private lemma log_ratio_bounds :
    (84 / 53 : ℝ) < Real.log 3 / Real.log 2 ∧
    Real.log 3 / Real.log 2 < (65 / 41 : ℝ) ∧
    (58 / 25 : ℝ) < Real.log 5 / Real.log 2 ∧
    Real.log 5 / Real.log 2 < (7 / 3 : ℝ) ∧
    Real.log 3 / Real.log 2 < (1539 / 971 : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_pow_lt : ∀ {a b : ℝ} {p q : ℕ}, 0 < a → 0 < b → a ^ p < b ^ q →
      (p : ℝ) * Real.log a < (q : ℝ) * Real.log b := fun ha hb hlt => by
    have h := Real.log_lt_log (pow_pos ha _) hlt
    rwa [Real.log_pow, Real.log_pow] at h
  have h1 : (84 / 53 : ℝ) < Real.log 3 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2]
    have := hlog_pow_lt (a := 2) (b := 3) (p := 84) (q := 53) (by norm_num) (by norm_num) (by norm_num)
    push_cast at this; linarith
  have h2 : Real.log 3 / Real.log 2 < (65 / 41 : ℝ) := by
    rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    have := hlog_pow_lt (a := 3) (b := 2) (p := 41) (q := 65) (by norm_num) (by norm_num) (by norm_num)
    push_cast at this; linarith
  have h3 : (58 / 25 : ℝ) < Real.log 5 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2]
    have := hlog_pow_lt (a := 2) (b := 5) (p := 58) (q := 25) (by norm_num) (by norm_num) (by norm_num)
    push_cast at this; linarith
  have h4 : Real.log 5 / Real.log 2 < (7 / 3 : ℝ) := by
    rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    have := hlog_pow_lt (a := 5) (b := 2) (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num)
    push_cast at this; linarith
  have h5 : Real.log 3 / Real.log 2 < (1539 / 971 : ℝ) := by
    rw [div_lt_div_iff₀ hlog2 (by norm_num)]
    have h53 : (3 : ℝ) ^ (53 : ℕ) < (2 : ℝ) ^ (84 : ℕ) * (1002091 / 1000000 : ℝ) := by norm_num
    have h41 : (3 : ℝ) ^ (41 : ℕ) < (2 : ℝ) ^ (65 : ℕ) * (988603 / 1000000 : ℝ) := by norm_num
    have h306 : (3 : ℝ) ^ (306 : ℕ) < (2 : ℝ) ^ (485 : ℕ) * (999 / 1000 : ℝ) := by
      have hmul := mul_lt_mul'' (pow_lt_pow_left₀ h53 (by positivity) (by norm_num : 5 ≠ 0)) h41
        (by positivity) (by positivity)
      rw [← pow_mul, ← pow_add, mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add] at hmul
      exact hmul.trans (mul_lt_mul_of_pos_left (by norm_num) (by positivity))
    have h971 : (3 : ℝ) ^ (971 : ℕ) < (2 : ℝ) ^ (1539 : ℕ) := by
      have hmul := mul_lt_mul'' (pow_lt_pow_left₀ h306 (by positivity) (by norm_num : 3 ≠ 0)) h53
        (by positivity) (by positivity)
      rw [← pow_mul, ← pow_add, mul_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add] at hmul
      exact hmul.trans ((mul_lt_mul_of_pos_left (by norm_num) (by positivity)).trans_eq (mul_one _))
    have := hlog_pow_lt (a := 3) (b := 2) (p := 971) (q := 1539) (by norm_num) (by norm_num) h971
    push_cast at this; linarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Exact closed form at `m = 4`: `cksuOmega ((3/2)^(4/3)) 4 = 10 log_3(2) - 4`. -/
theorem cksuOmega_at_four :
    cksuOmega ((3 / 2 : ℝ) ^ ((4 : ℝ) / 3)) 4 = 10 * Real.log 2 / Real.log 3 - 4 := by
  unfold cksuOmega
  have hlog3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  rw [show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num,
      Real.log_div (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos h32 _)),
      Real.log_rpow h32, Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; field_simp [hlog3]; ring

/-- Exact integer-`m` minimization of `cksuOmega ((3/2)^(4/3)) m` at `m = 4` for all `m ≥ 3`. -/
theorem cksuOmega_min_at_four {m : ℕ} (hm : 3 ≤ m) :
    10 * Real.log 2 / Real.log 3 - 4 ≤ cksuOmega ((3 / 2 : ℝ) ^ ((4 : ℝ) / 3)) m := by
  rcases log_ratio_bounds with ⟨hx_lo, hx_hi, hy_lo, hy_hi, _⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h32 : (0 : ℝ) < 3 / 2 := by norm_num
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm1 : (0 : ℝ) < Real.log ((m : ℝ) - 1) := Real.log_pos (by linarith)
  have hrew : cksuOmega ((3 / 2 : ℝ) ^ ((4 : ℝ) / 3)) m =
      (3 * Real.log (m : ℝ) - 4 * (Real.log 3 - Real.log 2)) / Real.log ((m : ℝ) - 1) := by
    unfold cksuOmega
    rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt (Real.rpow_pos_of_pos h32 _)),
        Real.log_rpow h32, Real.log_div (by norm_num) (by norm_num)]; ring
  rw [hrew, le_div_iff₀ hlogm1]
  set x : ℝ := Real.log 3 / Real.log 2
  have hxpos : 0 < x := by linarith
  have hlog3_eq : Real.log 3 = x * Real.log 2 := (div_mul_cancel₀ _ (ne_of_gt hlog2)).symm
  have h10x : 10 * Real.log 2 / Real.log 3 = 10 / x := by
    rw [hlog3_eq]; field_simp [ne_of_gt hlog2, ne_of_gt hxpos]
  match m with
  | 3 =>
    rw [show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num, show ((3 : ℕ) : ℝ) = 3 by norm_num, h10x, hlog3_eq]
    have hq : 10 / x - 4 ≤ 4 - x := by rw [div_sub' (ne_of_gt hxpos), div_le_iff₀ hxpos]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hq hlog2.le]
  | 4 =>
    have h4 := cksuOmega_at_four; rw [hrew] at h4
    exact le_of_eq ((eq_div_iff (ne_of_gt hlogm1)).mp h4.symm)
  | 5 =>
    rw [show ((5 : ℕ) : ℝ) - 1 = (2 : ℝ) ^ (2 : ℕ) by norm_num,
        show ((5 : ℕ) : ℝ) = 5 by norm_num, Real.log_pow, h10x]
    push_cast
    set y : ℝ := Real.log 5 / Real.log 2
    have hlog5_eq : Real.log 5 = y * Real.log 2 := (div_mul_cancel₀ (Real.log 5) (ne_of_gt hlog2)).symm
    rw [hlog3_eq, hlog5_eq]
    have hp : (10 / x - 4) * 2 ≤ 3 * y - 4 * (x - 1) := by
      rw [show (10 / x - 4) * 2 = (20 - 8 * x) / x by field_simp [ne_of_gt hxpos]; ring,
          div_le_iff₀ hxpos]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hp hlog2.le]
  | 6 =>
    rw [show ((6 : ℕ) : ℝ) - 1 = 5 by norm_num, show ((6 : ℕ) : ℝ) = 2 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), h10x]
    set y : ℝ := Real.log 5 / Real.log 2
    have hlog5_eq : Real.log 5 = y * Real.log 2 := (div_mul_cancel₀ (Real.log 5) (ne_of_gt hlog2)).symm
    rw [hlog3_eq, hlog5_eq]
    have hp : (10 / x - 4) * y ≤ 7 - x := by
      rw [show (10 / x - 4) * y = ((10 - 4 * x) * y) / x by field_simp [ne_of_gt hxpos],
          div_le_iff₀ hxpos]; nlinarith
    linarith [mul_le_mul_of_nonneg_right hp hlog2.le]
  | m + 7 =>
    have hm7 : (((m + 7 : ℕ) : ℝ) - 1) = ((m + 6 : ℕ) : ℝ) := by push_cast; ring
    have hpow_ineq : ((m + 6 : ℕ) : ℝ) ^ (7 : ℕ) * (3 : ℝ) ^ (12 : ℕ) ≤
        ((m + 7 : ℕ) : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (12 : ℕ) := by
      by_cases hlt12 : m < 5
      · interval_cases m <;> norm_num
      · have hge12 : (12 : ℝ) ≤ ((m + 7 : ℕ) : ℝ) := by exact_mod_cast (by omega : 12 ≤ m + 7)
        have hstep1 := pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (by omega : m + 6 ≤ m + 7) : ((m + 6 : ℕ) : ℝ) ≤ ((m + 7 : ℕ) : ℝ)) 7
        have hstep2 : (3 : ℝ) ^ (12 : ℕ) ≤ ((m + 7 : ℕ) : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (12 : ℕ) := by
          have : (3 : ℝ) ^ (12 : ℕ) ≤ (12 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (12 : ℕ) := by norm_num
          nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12) hge12 2]
        calc ((m + 6 : ℕ) : ℝ) ^ (7 : ℕ) * (3 : ℝ) ^ (12 : ℕ)
            ≤ ((m + 7 : ℕ) : ℝ) ^ (7 : ℕ) * (((m + 7 : ℕ) : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (12 : ℕ)) :=
              mul_le_mul hstep1 hstep2 (by positivity) (by positivity)
          _ = ((m + 7 : ℕ) : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (12 : ℕ) := by ring
    have hlog := Real.log_le_log (by positivity) hpow_ineq
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    simp only [Nat.cast_ofNat] at hlog
    have hα_lt : 10 * Real.log 2 / Real.log 3 - 4 ≤ (7 / 3 : ℝ) := by
      rw [h10x]; have : 10 / x < 19 / 3 := by rw [div_lt_iff₀ hxpos]; linarith
      linarith
    rw [hm7] at hlogm1 ⊢
    exact (mul_le_mul_of_nonneg_right hα_lt hlogm1.le).trans (by linarith)

/-- Unconditional CKSU matrix-multiplication lower barrier (Corollary 3.4):
for EVERY Strong USP `U : Fin s → Fin k → Fin 3` (`s, k ≥ 1`) and EVERY integer `m ≥ 3`,
`2.30929 < 10 log_3(2) - 4 ≤ cksuOmega ((s!)^{1/(sk)}) m`. -/
theorem cksu_omega_ge_ten_log3_two_sub_four {s k : ℕ} {U : Fin s → Fin k → Fin 3}
    (hU : IsStrongUSP U) (hs : 1 ≤ s) (hk : 1 ≤ k) {m : ℕ} (hm : 3 ≤ m) :
    (2.30929 : ℝ) < 10 * Real.log 2 / Real.log 3 - 4 ∧
      10 * Real.log 2 / Real.log 3 - 4 ≤
        cksuOmega ((s.factorial : ℝ) ^ (1 / ((s * k : ℕ) : ℝ))) m := by
  constructor
  · rcases log_ratio_bounds with ⟨_, _, _, _, htight⟩
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
    have h971 : (971 / 1539 : ℝ) < Real.log 2 / Real.log 3 := by
      rw [div_lt_div_iff₀ (by norm_num) hlog3]
      linarith [(div_lt_iff₀ hlog2).mp htight]
    have : 10 * Real.log 2 / Real.log 3 = 10 * (Real.log 2 / Real.log 3) := by ring
    linarith [show (2.30929 : ℝ) < 10 * (971 / 1539 : ℝ) - 4 by norm_num]
  · have hC := strong_usp_effective_capacity_le hU hs hk
    have hCpos : (0 : ℝ) < (s.factorial : ℝ) ^ (1 / ((s * k : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.factorial_pos s) _
    have hC0pos : (0 : ℝ) < (3 / 2 : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlogm1 : (0 : ℝ) < Real.log ((m : ℝ) - 1) := Real.log_pos (by linarith)
    refine (cksuOmega_min_at_four hm).trans ?_
    unfold cksuOmega
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hm_pos hC0pos) (div_le_div_of_nonneg_left hm_pos.le hCpos hC))
      (by norm_num)) hlogm1.le

/-! ### Section 4: Universal Characteristic-2 `Hdet₁` Slice-Rank Criterion
    & Exact `B_{3q^2}` Block-Tensor Refutation -/

/-- Combinatorial first hyperdeterminant `Hdet₁(M) = ∑_{σ, τ ∈ S_s} ∏_a M_{a, σ(a), τ(a)}`. -/
def hdet1 {K : Type*} [CommRing K] {s : ℕ} (M : Tensor3 K (Fin s) (Fin s) (Fin s)) : K :=
  ∑ σ : Equiv.Perm (Fin s), ∑ τ : Equiv.Perm (Fin s), ∏ a : Fin s, M a (σ a) (τ a)

private lemma sum_eq_zero_of_fpf_involution_char2 {α M : Type*} [DecidableEq α] [AddCommGroup M]
    (hchar2 : ∀ x : M, x + x = 0) (Φ : α → α)
    (hinv : ∀ x, Φ (Φ x) = x) (hfpf : ∀ x, Φ x ≠ x) (g : α → M) (hg : ∀ x, g (Φ x) = g x) :
    ∀ S : Finset α, (∀ x ∈ S, Φ x ∈ S) → ∑ x ∈ S, g x = 0 := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro hclosed
    by_cases hEmpty : S = ∅
    · simp [hEmpty]
    · rcases Finset.nonempty_iff_ne_empty.mpr hEmpty with ⟨x, hx⟩
      let S₁ := S.erase x
      let S' := S₁.erase (Φ x)
      have hΦx_S₁ : Φ x ∈ S₁ := Finset.mem_erase.mpr ⟨hfpf x, hclosed x hx⟩
      have hcard_lt : S'.card < n := by
        have h1 := Finset.card_erase_add_one hx
        have h2 := Finset.card_erase_add_one hΦx_S₁
        dsimp only [S₁, S'] at h2 ⊢; omega
      have hclosed' : ∀ y ∈ S', Φ y ∈ S' := fun y hy => by
        have hy1 := Finset.mem_erase.mp hy
        have hy2 := Finset.mem_erase.mp hy1.2
        exact Finset.mem_erase.mpr ⟨fun heq => hy2.1 (by rw [← hinv y, heq, hinv]),
          Finset.mem_erase.mpr ⟨fun heq => hy1.1 (by rw [← hinv y, heq]), hclosed y hy2.2⟩⟩
      rw [← Finset.add_sum_erase S g hx, ← Finset.add_sum_erase S₁ g hΦx_S₁, ← add_assoc,
          hg x, hchar2 (g x), zero_add, ih S'.card hcard_lt S' rfl hclosed']

private lemma prod_split_two {K : Type*} [CommMonoid K] {s : ℕ} {a₁ a₂ : Fin s} (hne : a₁ ≠ a₂)
    (f : Fin s → K) :
    ∏ a : Fin s, f a = f a₁ * f a₂ * ∏ a ∈ (Finset.univ.erase a₁).erase a₂, f a := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a₁),
      ← Finset.mul_prod_erase (Finset.univ.erase a₁) f
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a₂⟩), mul_assoc]

/-- Characteristic-2 Hyperdeterminant Slice-Rank Criterion (Theorem 4.1):
over any field `K` of characteristic `2`, `Hdet₁(M) ≠ 0` implies `sr_K(M) = s`. -/
theorem char2_hdet1_ne_zero_implies_sliceRank_ge {K : Type*} [Field K] [CharP K 2] {s r : ℕ}
    {M : Tensor3 K (Fin s) (Fin s) (Fin s)} (hM : hdet1 M ≠ 0) (hSR : HasSliceRankLe M r) :
    s ≤ r := by
  by_contra hlt; push Not at hlt
  rcases hSR with ⟨S, hS, hEq⟩
  have hchar2 : ∀ x : K, x + x = 0 := fun x => by
    have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    calc x + x = (2 : K) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hexpand : hdet1 M =
      ∑ f : Fin s → Fin r, ∑ p : Equiv.Perm (Fin s) × Equiv.Perm (Fin s),
        ∏ a : Fin s, S (f a) a (p.1 a) (p.2 a) := by
    unfold hdet1; simp_rw [hEq, Fintype.prod_sum]; rw [← Fintype.sum_prod_type', Finset.sum_comm]
  apply hM; rw [hexpand]
  refine Finset.sum_eq_zero fun f _ => ?_
  have ⟨a₁, a₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [hlt])
  let π : Equiv.Perm (Fin s) := Equiv.swap a₁ a₂
  have hπ_ne : π ≠ 1 := fun h => hne (by simpa [π] using (congrArg (fun e : Equiv.Perm (Fin s) => e a₁) h).symm)
  have hπ_sq : π * π = 1 := Equiv.swap_mul_self a₁ a₂
  let g : Equiv.Perm (Fin s) × Equiv.Perm (Fin s) → K := fun p => ∏ a : Fin s, S (f a) a (p.1 a) (p.2 a)
  have hrest_swap : ∀ (σ τ : Equiv.Perm (Fin s)) (b₁ b₂ : Bool),
      ∏ a ∈ (Finset.univ.erase a₁).erase a₂,
        S (f a) a ((if b₁ then σ * π else σ) a) ((if b₂ then τ * π else τ) a) =
      ∏ a ∈ (Finset.univ.erase a₁).erase a₂, S (f a) a (σ a) (τ a) := fun σ τ b₁ b₂ =>
    Finset.prod_congr rfl fun a ha => by
      have hne2 : a ≠ a₂ := (Finset.mem_erase.mp ha).1
      have hne1 : a ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
      cases b₁ <;> cases b₂ <;> simp [π, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have hinv_zero : ∀ (b₁ b₂ : Bool), (b₁ = true ∨ b₂ = true) →
      (∀ σ τ : Equiv.Perm (Fin s),
        S (f a₁) a₁ ((if b₁ then σ * π else σ) a₁) ((if b₂ then τ * π else τ) a₁) *
        S (f a₂) a₂ ((if b₁ then σ * π else σ) a₂) ((if b₂ then τ * π else τ) a₂) =
        S (f a₁) a₁ (σ a₁) (τ a₁) * S (f a₂) a₂ (σ a₂) (τ a₂)) →
      ∑ p : Equiv.Perm (Fin s) × Equiv.Perm (Fin s), g p = 0 := fun b₁ b₂ hb hpair =>
    sum_eq_zero_of_fpf_involution_char2 hchar2
      (fun p => (if b₁ then p.1 * π else p.1, if b₂ then p.2 * π else p.2))
      (fun p => by cases b₁ <;> cases b₂ <;> simp [mul_assoc, hπ_sq])
      (fun p hp => by
        rcases hb with rfl | rfl
        · exact hπ_ne (mul_left_cancel (a := p.1) (by simpa using congrArg Prod.fst hp))
        · exact hπ_ne (mul_left_cancel (a := p.2) (by simpa using congrArg Prod.snd hp)))
      g (fun ⟨σ, τ⟩ => by
        dsimp [g]; rw [prod_split_two hne, prod_split_two hne, hrest_swap σ τ b₁ b₂, hpair σ τ])
      Finset.univ (fun _ _ => Finset.mem_univ _)
  rcases hS (f a₁) with ⟨u, B, h1⟩ | ⟨v, A, h2⟩ | ⟨w, C, h3⟩
  · exact hinv_zero true true (Or.inl rfl) fun σ τ => by
      simp only [↓reduceIte, Equiv.Perm.mul_apply, π, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [← hfeq, h1, h1, h1, h1]; ring
  · exact hinv_zero true false (Or.inl rfl) fun σ τ => by
      simp only [↓reduceIte, Bool.false_eq_true, Equiv.Perm.mul_apply, π, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [← hfeq, h2, h2, h2, h2]; ring
  · exact hinv_zero false true (Or.inr rfl) fun σ τ => by
      simp only [↓reduceIte, Bool.false_eq_true, Equiv.Perm.mul_apply, π, Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [← hfeq, h3, h3, h3, h3]; ring

/-- Exact slice-rank characterization from `Hdet₁ ≠ 0` in characteristic `2`. -/
theorem char2_hdet1_ne_zero_implies_sliceRank_eq {K : Type*} [Field K] [CharP K 2] {s : ℕ}
    {M : Tensor3 K (Fin s) (Fin s) (Fin s)} (hM : hdet1 M ≠ 0) (r : ℕ) :
    HasSliceRankLe M r ↔ s ≤ r :=
  ⟨char2_hdet1_ne_zero_implies_sliceRank_ge hM,
   fun hr => hasSliceRankLe_mono hr (by simpa using hasSliceRankLe_card_left M)⟩

private lemma hdet1_eq_one_of_unique_transversal {K : Type*} [CommRing K] {s : ℕ}
    (P : Fin s → Fin s → Fin s → Prop) [∀ a b c, Decidable (P a b c)]
    (hdiag : ∀ a, P a a a)
    (huniq : ∀ σ τ : Equiv.Perm (Fin s), (∀ a, P a (σ a) (τ a)) → σ = 1 ∧ τ = 1) :
    hdet1 (fun a b c => if P a b c then (1 : K) else 0) = 1 := by
  unfold hdet1
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin s))]
  · rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin s))]
    · exact Finset.prod_eq_one fun a _ => by simp [hdiag a]
    · intro τ _ hτ
      have ⟨a, ha⟩ : ∃ a, ¬ P a a (τ a) := by
        by_contra hall; push Not at hall; exact hτ (huniq 1 τ hall).2
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro σ _ hσ
    refine Finset.sum_eq_zero fun τ _ => ?_
    have ⟨a, ha⟩ : ∃ a, ¬ P a (σ a) (τ a) := by
      by_contra hall; push Not at hall; exact hσ (huniq σ τ hall).1
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha])
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Support tensor `M(U) ∈ {0, 1}^{s × s × s}` of a puzzle `U`. -/
def supportTensor (K : Type*) [Zero K] [One K] {s k : ℕ} (U : Fin s → Fin k → Fin 3) :
    Tensor3 K (Fin s) (Fin s) (Fin s) :=
  fun a b c => if RowCompatible (U a) (U b) (U c) then 1 else 0

/-- For every Strong USP `U`, its support tensor has `Hdet₁(M(U)) = 1` over every ring `K`. -/
theorem strong_usp_support_tensor_hdet1_eq_one (K : Type*) [CommRing K] {s k : ℕ}
    {U : Fin s → Fin k → Fin 3} (hU : IsStrongUSP U) :
    hdet1 (supportTensor K U) = 1 :=
  hdet1_eq_one_of_unique_transversal (fun a b c => RowCompatible (U a) (U b) (U c))
    (fun a => rowCompatible_diag (U a)) (fun σ τ h => hU σ τ fun i j => h i j)

/-- Corollary 4.2 (characteristic 2): every Strong USP support tensor `M(U)` (tight or non-tight)
has exact full slice rank `|U|` over every field `K` of characteristic `2`. -/
theorem strong_usp_support_tensor_char2_sliceRank_eq {K : Type*} [Field K] [CharP K 2]
    {s k : ℕ} {U : Fin s → Fin k → Fin 3} (hU : IsStrongUSP U) (r : ℕ) :
    HasSliceRankLe (supportTensor K U) r ↔ s ≤ r :=
  char2_hdet1_ne_zero_implies_sliceRank_eq
    (by rw [strong_usp_support_tensor_hdet1_eq_one K hU]; exact one_ne_zero) r

/-- Minimal `3 × 3 × 3` non-tight unique-transversal support predicate `M_{nt3}`. -/
def IsMnt3Support (u v w : Fin 3) : Prop :=
  (u = 0 ∧ v = 0 ∧ w = 0) ∨ (u = 1 ∧ v = 1 ∧ w = 1) ∨ (u = 2 ∧ v = 2 ∧ w = 2) ∨
  (u = 0 ∧ v = 0 ∧ w = 1) ∨ (u = 0 ∧ v = 1 ∧ w = 0) ∨ (u = 1 ∧ v = 0 ∧ w = 0) ∨
  (u = 1 ∧ v = 2 ∧ w = 2) ∨ (u = 2 ∧ v = 1 ∧ w = 2) ∨ (u = 2 ∧ v = 2 ∧ w = 1)

instance instDecidableIsMnt3Support (u v w : Fin 3) : Decidable (IsMnt3Support u v w) := by
  unfold IsMnt3Support; infer_instance

/-- The minimal `3 × 3 × 3` non-tight unique-transversal tensor `M_{nt3}`. -/
def Mnt3 (K : Type*) [Zero K] [One K] : Tensor3 K (Fin 3) (Fin 3) (Fin 3) :=
  fun u v w => if IsMnt3Support u v w then 1 else 0

/-- `M_{nt3}` has unique transversal `(id, id)`, hence `Hdet₁(M_{nt3}) = 1` over every ring `K`. -/
theorem Mnt3_hdet1_eq_one (K : Type*) [CommRing K] : hdet1 (Mnt3 K) = 1 :=
  hdet1_eq_one_of_unique_transversal IsMnt3Support (fun a => by fin_cases a <;> decide) fun σ τ h => by
    have h2 : (σ 2 = 2 ∧ τ 2 = 2) ∨ (σ 2 = 1 ∧ τ 2 = 2) ∨ (σ 2 = 2 ∧ τ 2 = 1) := by
      have := h 2; revert this; generalize σ 2 = x, τ 2 = y; fin_cases x <;> fin_cases y <;> decide
    have h1 : (σ 1 = 1 ∧ τ 1 = 1) ∨ (σ 1 = 0 ∧ τ 1 = 0) ∨ (σ 1 = 2 ∧ τ 1 = 2) := by
      have := h 1; revert this; generalize σ 1 = x, τ 1 = y; fin_cases x <;> fin_cases y <;> decide
    have h0 : (σ 0 = 0 ∧ τ 0 = 0) ∨ (σ 0 = 0 ∧ τ 0 = 1) ∨ (σ 0 = 1 ∧ τ 0 = 0) := by
      have := h 0; revert this; generalize σ 0 = x, τ 0 = y; fin_cases x <;> fin_cases y <;> decide
    have hσ01 : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
    have hσ02 : σ 0 ≠ σ 2 := fun e => absurd (σ.injective e) (by decide)
    have hσ12 : σ 1 ≠ σ 2 := fun e => absurd (σ.injective e) (by decide)
    have hτ01 : τ 0 ≠ τ 1 := fun e => absurd (τ.injective e) (by decide)
    have hτ02 : τ 0 ≠ τ 2 := fun e => absurd (τ.injective e) (by decide)
    have hτ12 : τ 1 ≠ τ 2 := fun e => absurd (τ.injective e) (by decide)
    rcases h2 with ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩ | ⟨hs2, ht2⟩ <;>
    rcases h1 with ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ | ⟨hs1, ht1⟩ <;>
    rcases h0 with ⟨hs0, ht0⟩ | ⟨hs0, ht0⟩ | ⟨hs0, ht0⟩ <;>
    try (exfalso; simp_all; done)
    exact ⟨Equiv.ext fun x => by fin_cases x <;> simp [hs0, hs1, hs2],
           Equiv.ext fun x => by fin_cases x <;> simp [ht0, ht1, ht2]⟩

/-- `M_{nt3}` is non-tight by Farkas duality. -/
theorem Mnt3_non_tight :
    ¬ ∃ (α β γ : Fin 3 → ℝ),
      (∀ u : Fin 3, α u + β u + γ u = 0) ∧
      (∀ u v w : Fin 3, IsMnt3Support u v w → ¬ (u = v ∧ v = w) → 0 < α u + β v + γ w) := by
  rintro ⟨α, β, γ, hd, ho⟩
  linarith [hd 0, hd 1, hd 2, ho 0 0 1 (by decide) (by decide), ho 0 1 0 (by decide) (by decide),
    ho 1 0 0 (by decide) (by decide), ho 1 2 2 (by decide) (by decide),
    ho 2 1 2 (by decide) (by decide), ho 2 2 1 (by decide) (by decide)]

/-- Explicit identity-block counterexample `T₆ ∈ {0, ±1}^{6×6×6}` supported strictly inside
`M_{nt3}` with diagonal blocks `I₂` (Theorem 4.4(i)). -/
def T6 (K : Type*) [CommRing K] : Tensor3 K (Fin 3 × Fin 2) (Fin 3 × Fin 2) (Fin 3 × Fin 2) :=
  fun ⟨u, i⟩ ⟨v, j⟩ ⟨w, l⟩ =>
    if u = v ∧ v = w then (if i = j ∧ j = l then 1 else 0)
    else if u = 2 ∧ v = 1 ∧ w = 2 then (if i = 0 ∧ j = 0 ∧ l = 0 then 1 else 0)
    else if u = 2 ∧ v = 2 ∧ w = 1 then (if i = 1 ∧ j = 0 ∧ l = 0 then 1 else 0)
    else if u = 1 ∧ v = 2 ∧ w = 2 then (if i = 0 ∧ j = 1 ∧ l = 1 then -1 else 0)
    else 0

theorem T6_sliceRank_le_five (K : Type*) [CommRing K] : HasSliceRankLe (T6 K) 5 := by
  let S : Fin 5 → Tensor3 K (Fin 3 × Fin 2) (Fin 3 × Fin 2) (Fin 3 × Fin 2)
    | ⟨0, _⟩ => fun p q r => (if p = (0, 0) then 1 else 0) * T6 K (0, 0) q r
    | ⟨1, _⟩ => fun p q r => (if p = (0, 1) then 1 else 0) * T6 K (0, 1) q r
    | ⟨2, _⟩ => fun p q r => (if p = (1, 1) then 1 else 0) * T6 K (1, 1) q r
    | ⟨3, _⟩ => fun p q r =>
        ((if p = (1, 0) then (1 : K) else 0) - (if p = (2, 1) then 1 else 0)) * T6 K (1, 0) q r
    | ⟨4, _⟩ => fun p q r =>
        (if q = (1, 0) ∨ q = (2, 0) then (1 : K) else 0) *
        (if p = (2, 0) ∧ r = (2, 0) then 1
         else if p = (2, 1) ∧ r = (1, 0) then 1 else 0)
  refine ⟨S, fun t => ?_, fun ⟨u, i⟩ ⟨v, j⟩ ⟨w, l⟩ => ?_⟩
  · fin_cases t
    · exact Or.inl ⟨fun p => if p = (0, 0) then 1 else 0, fun q r => T6 K (0, 0) q r, fun _ _ _ => rfl⟩
    · exact Or.inl ⟨fun p => if p = (0, 1) then 1 else 0, fun q r => T6 K (0, 1) q r, fun _ _ _ => rfl⟩
    · exact Or.inl ⟨fun p => if p = (1, 1) then 1 else 0, fun q r => T6 K (1, 1) q r, fun _ _ _ => rfl⟩
    · exact Or.inl ⟨fun p => (if p = (1, 0) then 1 else 0) - (if p = (2, 1) then 1 else 0),
        fun q r => T6 K (1, 0) q r, fun _ _ _ => rfl⟩
    · exact Or.inr (Or.inl ⟨fun q => if q = (1, 0) ∨ q = (2, 0) then 1 else 0,
        fun p r => if p = (2, 0) ∧ r = (2, 0) then 1 else if p = (2, 1) ∧ r = (1, 0) then 1 else 0,
        fun _ _ _ => rfl⟩)
  · rw [Fin.sum_univ_five]
    fin_cases u <;> fin_cases i
    · simp [S]
    · simp [S]
    · simp [S]
    · simp [S]
    · fin_cases v <;> fin_cases w <;> (simp only [S, T6]; fin_cases j <;> fin_cases l <;> simp)
    · fin_cases v <;> fin_cases w <;> (simp only [S, T6]; fin_cases j <;> fin_cases l <;> simp)

/-- Explicit `3 q^2 × 3 q^2 × 3 q^2` block tensor `B_{3q^2}` over ANY commutative ring `K`
whose diagonal blocks are `MM_{⟨q⟩}` and whose block support sits strictly inside `M_{nt3}`
(Theorem 4.4(ii)). -/
def B3q2 (K : Type*) [CommRing K] (q : ℕ) :
    Tensor3 K (Fin 3 × Fin q × Fin q) (Fin 3 × Fin q × Fin q) (Fin 3 × Fin q × Fin q) :=
  let a : ℕ := (q + 1) / 2
  fun ⟨u, p⟩ ⟨v, q'⟩ ⟨w, r⟩ =>
    if u = v ∧ v = w then mmTensor K (Fin q) p q' r
    else if u = 2 ∧ v = 1 ∧ w = 2 then
      if p.2.1 < a then mmTensor K (Fin q) p q' r else 0
    else if u = 1 ∧ v = 2 ∧ w = 2 then
      if h : p.2.1 + a < q then - mmTensor K (Fin q) (p.1, ⟨p.2.1 + a, h⟩) q' r else 0
    else if u = 2 ∧ v = 2 ∧ w = 1 then
      if h : a ≤ p.2.1 then mmTensor K (Fin q) (p.1, ⟨p.2.1 - a, by omega⟩) q' r else 0
    else 0

lemma B3q2_diag_block (K : Type*) [CommRing K] (q : ℕ) (u : Fin 3) (p q' r : Fin q × Fin q) :
    B3q2 K q (u, p) (u, q') (u, r) = mmTensor K (Fin q) p q' r := by simp [B3q2]

lemma B3q2_support_subset_Mnt3 (K : Type*) [CommRing K] (q : ℕ)
    (u v w : Fin 3) (p q' r : Fin q × Fin q)
    (h : B3q2 K q (u, p) (v, q') (w, r) ≠ 0) : IsMnt3Support u v w := by
  unfold B3q2 at h; dsimp only at h
  by_cases h1 : u = v ∧ v = w
  · rcases h1 with ⟨rfl, rfl⟩; fin_cases u <;> decide
  · rw [if_neg h1] at h
    by_cases h2 : u = 2 ∧ v = 1 ∧ w = 2
    · rcases h2 with ⟨rfl, rfl, rfl⟩; decide
    · rw [if_neg h2] at h
      by_cases h3 : u = 1 ∧ v = 2 ∧ w = 2
      · rcases h3 with ⟨rfl, rfl, rfl⟩; decide
      · rw [if_neg h3] at h
        by_cases h4 : u = 2 ∧ v = 2 ∧ w = 1
        · rcases h4 with ⟨rfl, rfl, rfl⟩; decide
        · rw [if_neg h4] at h; exact absurd rfl h

/-- Refutation of Block-Tensor Slice-Rank Supermultiplicativity (Theorem 4.4(ii)):
over every commutative ring `K` and every `q : ℕ`, `B_{3q^2}` has slice rank at most
`2 q^2 + q * ((q + 1) / 2)`, which is strictly less than `3 q^2` for all `q ≥ 2`. -/
theorem block_tensor_B3q2_sliceRank_refutation (K : Type*) [CommRing K] (q : ℕ) :
    HasSliceRankLe (B3q2 K q) (2 * q ^ 2 + q * ((q + 1) / 2)) ∧
      (2 ≤ q → 2 * q ^ 2 + q * ((q + 1) / 2) < 3 * q ^ 2) := by
  constructor
  · let a : ℕ := (q + 1) / 2
    let Idx := Sum (Fin q × Fin q) (Sum (Fin q × Fin q) (Fin q × Fin a))
    let eIdx : Fin (2 * q ^ 2 + q * a) ≃ Idx :=
      (Fintype.equivFinOfCardEq (by simp [Idx]; ring)).symm
    let S₀ : (Fin q × Fin q) → Tensor3 K (Fin 3 × Fin q × Fin q) (Fin 3 × Fin q × Fin q) (Fin 3 × Fin q × Fin q) :=
      fun p₀ x y z => (if x = (0, p₀) then (1 : K) else 0) * B3q2 K q (0, p₀) y z
    let S₁ : (Fin q × Fin q) → Tensor3 K (Fin 3 × Fin q × Fin q) (Fin 3 × Fin q × Fin q) (Fin 3 × Fin q × Fin q) :=
      fun p₀ x y z => ((if x = (1, p₀) then (1 : K) else 0) -
        (if h : p₀.2.1 + a < q then (if x = (2, (p₀.1, ⟨p₀.2.1 + a, h⟩)) then (1 : K) else 0) else 0)) *
        B3q2 K q (1, p₀) y z
    let S₂ : (Fin q × Fin a) → Tensor3 K (Fin 3 × Fin q × Fin q) (Fin 3 × Fin q × Fin q) (Fin 3 × Fin q × Fin q) :=
      fun ⟨k₀, j₀⟩ x y z =>
        (if (y.1 = 1 ∨ y.1 = 2) ∧ y.2.1.1 = j₀.1 ∧ y.2.2 = k₀ then (1 : K) else 0) *
        (if x.1 = 2 ∧ x.2.2.1 = j₀.1 ∧ z.1 = 2 ∧ z.2.1 = k₀ ∧ z.2.2 = x.2.1 then (1 : K)
         else if x.1 = 2 ∧ x.2.2.1 = j₀.1 + a ∧ z.1 = 1 ∧ z.2.1 = k₀ ∧ z.2.2 = x.2.1 then 1 else 0)
    let Sfun := Sum.elim S₀ (Sum.elim S₁ S₂)
    refine ⟨fun t => Sfun (eIdx t), fun t => ?_, fun ⟨u, i, j⟩ ⟨v, j', k'⟩ ⟨w, k'', i''⟩ => ?_⟩
    · rcases h : eIdx t with p₀ | (p₀ | ⟨k₀, j₀⟩)
      · exact Or.inl ⟨fun x => if x = (0, p₀) then 1 else 0, fun y z => B3q2 K q (0, p₀) y z,
          fun _ _ _ => by simp [Sfun, h, S₀]⟩
      · exact Or.inl ⟨fun x => (if x = (1, p₀) then (1 : K) else 0) -
            (if hlt : p₀.2.1 + a < q then (if x = (2, (p₀.1, ⟨p₀.2.1 + a, hlt⟩)) then (1 : K) else 0) else 0),
          fun y z => B3q2 K q (1, p₀) y z, fun _ _ _ => by simp [Sfun, h, S₁]⟩
      · exact Or.inr (Or.inl ⟨fun y => if (y.1 = 1 ∨ y.1 = 2) ∧ y.2.1.1 = j₀.1 ∧ y.2.2 = k₀ then 1 else 0,
          fun x z => if x.1 = 2 ∧ x.2.2.1 = j₀.1 ∧ z.1 = 2 ∧ z.2.1 = k₀ ∧ z.2.2 = x.2.1 then 1
            else if x.1 = 2 ∧ x.2.2.1 = j₀.1 + a ∧ z.1 = 1 ∧ z.2.1 = k₀ ∧ z.2.2 = x.2.1 then 1 else 0,
          fun _ _ _ => by simp [Sfun, h, S₂]⟩)
    · rw [← Equiv.sum_comp eIdx.symm]; simp only [Equiv.apply_symm_apply]
      change B3q2 K q (u, i, j) (v, j', k') (w, k'', i'') =
        ∑ x : Sum (Fin q × Fin q) (Sum (Fin q × Fin q) (Fin q × Fin a)), Sfun x (u, i, j) (v, j', k') (w, k'', i'')
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; simp only [Sfun, Sum.elim_inl, Sum.elim_inr]
      have hsum₀ : (∑ p₀ : Fin q × Fin q, S₀ p₀ (u, i, j) (v, j', k') (w, k'', i'')) =
          if u = 0 then B3q2 K q (0, i, j) (v, j', k') (w, k'', i'') else 0 := by
        by_cases hu : u = 0
        · subst hu; rw [if_pos rfl, Finset.sum_eq_single (i, j)]
          · simp [S₀]
          · intro p₀ _ hp₀; simp [S₀, hp₀.symm]
          · exact fun h => absurd (Finset.mem_univ _) h
        · rw [if_neg hu]; exact Finset.sum_eq_zero fun p₀ _ => by simp [S₀, hu]
      have hsum₁ : (∑ p₀ : Fin q × Fin q, S₁ p₀ (u, i, j) (v, j', k') (w, k'', i'')) =
          if u = 1 then B3q2 K q (1, i, j) (v, j', k') (w, k'', i'')
          else if h : u = 2 ∧ a ≤ j.1 then - B3q2 K q (1, i, ⟨j.1 - a, by omega⟩) (v, j', k') (w, k'', i'')
          else 0 := by
        by_cases hu1 : u = 1
        · subst hu1; rw [if_pos rfl, Finset.sum_eq_single (i, j)]
          · simp [S₁]
          · intro p₀ _ hp₀; dsimp only [S₁]
            have h1 : ¬ ((1 : Fin 3), (i, j)) = (1, p₀) := by simp [Ne.symm hp₀]
            by_cases hlt : p₀.2.1 + a < q <;> simp [h1, hlt]
          · exact fun h => absurd (Finset.mem_univ _) h
        · rw [if_neg hu1]
          by_cases hu2a : u = 2 ∧ a ≤ j.1
          · rw [dif_pos hu2a]; rcases hu2a with ⟨rfl, hja⟩
            let r₀ : Fin q := ⟨j.1 - a, by omega⟩
            have hr₀_add : r₀.1 + a < q := by dsimp [r₀]; omega
            rw [Finset.sum_eq_single (i, r₀)]
            · dsimp only [S₁]; rw [dif_pos hr₀_add]
              have heq2 : ((2 : Fin 3), (i, j)) = (2, (i, ⟨r₀.1 + a, hr₀_add⟩)) := by ext <;> simp [r₀]; omega
              simp [heq2]; rfl
            · intro p₀ _ hp₀; dsimp only [S₁]
              by_cases hlt : p₀.2.1 + a < q
              · have hne2 : ¬ ((2 : Fin 3), (i, j)) = (2, (p₀.1, ⟨p₀.2.1 + a, hlt⟩)) := fun heq => hp₀ (by
                  rcases Prod.mk.inj (Prod.mk.inj heq).2 with ⟨hi, hj⟩
                  have hjv : j.1 = p₀.2.1 + a := by simpa using congrArg Fin.val hj
                  exact Prod.ext hi.symm (Fin.ext (by dsimp [r₀]; omega)))
                simp [hlt, hne2]
              · simp [hlt]
            · exact fun h => absurd (Finset.mem_univ _) h
          · rw [dif_neg hu2a]; refine Finset.sum_eq_zero fun p₀ _ => ?_; dsimp only [S₁]
            by_cases hlt : p₀.2.1 + a < q
            · have hne2 : ¬ (u, (i, j)) = (2, (p₀.1, ⟨p₀.2.1 + a, hlt⟩)) := fun heq => by
                have hu2 : u = 2 := (Prod.mk.inj heq).1
                have hjv : j.1 = p₀.2.1 + a := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj heq).2).2
                exact hu2a ⟨hu2, by omega⟩
              simp [hu1, hlt, hne2]
            · simp [hu1, hlt]
      have hsum₂ : (∑ x : Fin q × Fin a, S₂ x (u, i, j) (v, j', k') (w, k'', i'')) =
          if (v = 1 ∨ v = 2) ∧ u = 2 ∧ j.1 < a ∧ j' = j ∧ w = 2 ∧ k'' = k' ∧ i'' = i then 1
          else if (v = 1 ∨ v = 2) ∧ u = 2 ∧ a ≤ j.1 ∧ j'.1 = j.1 - a ∧ w = 1 ∧ k'' = k' ∧ i'' = i then 1
          else 0 := by
        by_cases hjlt : j'.1 < a
        · rw [Finset.sum_eq_single (k', ⟨j'.1, hjlt⟩)]
          · dsimp only [S₂]
            by_cases hv : v = 1 ∨ v = 2
            · simp only [hv, true_and, and_self, ↓reduceIte, one_mul]
              by_cases h1 : u = 2 ∧ j.1 < a ∧ j' = j ∧ w = 2 ∧ k'' = k' ∧ i'' = i
              · rcases h1 with ⟨rfl, hja, rfl, rfl, rfl, rfl⟩; simp [hja]
              · rw [if_neg h1]
                by_cases h2 : u = 2 ∧ a ≤ j.1 ∧ j'.1 = j.1 - a ∧ w = 1 ∧ k'' = k' ∧ i'' = i
                · rcases h2 with ⟨rfl, _, _, rfl, rfl, rfl⟩; simp [show j.1 = j'.1 + a by omega]
                · rw [if_neg h2]; split_ifs with hc1 hc2
                  · exact absurd ⟨hc1.1, by omega, Fin.ext hc1.2.1.symm, hc1.2.2⟩ h1
                  · exact absurd ⟨hc2.1, by omega, by omega, hc2.2.2⟩ h2
                  · rfl
            · simp [hv]
          · intro ⟨k₀, j₀⟩ _ hne; dsimp only [S₂]
            rw [if_neg (fun ⟨_, hj0, hk0⟩ => hne (Prod.ext hk0.symm (Fin.ext hj0.symm))), zero_mul]
          · exact fun h => absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero fun ⟨_, j₀⟩ _ => by dsimp only [S₂]; rw [if_neg (fun h => by have := j₀.2; omega), zero_mul]]
          rw [if_neg (fun ⟨_, _, hja, rfl, _⟩ => hjlt hja),
              if_neg (fun ⟨_, _, _, hj'eq, _⟩ => by
                have := j.2; have : q ≤ 2 * a := by dsimp [a]; omega
                omega)]
      rw [hsum₀, hsum₁, hsum₂]
      fin_cases u
      · simp
      · simp
      · by_cases hja : j.1 < a
        · simp only [hja, not_le.mpr hja]
          fin_cases v <;> fin_cases w <;> simp [B3q2, mmTensor, hja, a] <;>
          (by_cases h : j = j' ∧ k' = k'' ∧ i'' = i
           · rcases h with ⟨rfl, rfl, rfl⟩; simp
           · rw [if_neg h, if_neg (by tauto)])
        · have hge : a ≤ j.1 := Nat.le_of_not_lt hja
          have heq_cond : ((⟨j.1 - a, by omega⟩ : Fin q) = j' ∧ k' = k'' ∧ i'' = i) ↔
              (j'.1 = j.1 - a ∧ k'' = k' ∧ i'' = i) :=
            ⟨fun ⟨h1, h2, h3⟩ => ⟨(congrArg Fin.val h1).symm, h2.symm, h3⟩,
             fun ⟨h1, h2, h3⟩ => ⟨Fin.ext h1.symm, h2.symm, h3⟩⟩
          simp only [hja, hge]
          fin_cases v <;> fin_cases w <;> simp [B3q2, mmTensor, hge, a, heq_cond]
  · intro hq; have : (q + 1) / 2 < q := by omega
    nlinarith

/-- Corollary 4.5: over any field `K` of characteristic `2`, every linear restriction
`T : Tensor3 K (Fin R) (Fin R) (Fin R)` of `B_{3q^2}` with `R > 2 q^2 + q ⌈q/2⌉`
has identically vanishing hyperdeterminant `Hdet₁(T) = 0`. -/
theorem twisted_B3q2_hdet1_eq_zero {K : Type*} [Field K] [CharP K 2] {q R : ℕ}
    {T : Tensor3 K (Fin R) (Fin R) (Fin R)}
    (hRest : IsRestriction (B3q2 K q) T)
    (hR : 2 * q ^ 2 + q * ((q + 1) / 2) < R) :
    hdet1 T = 0 := by
  by_contra hne
  have hSR := sliceRank_mono_restriction hRest (block_tensor_B3q2_sliceRank_refutation K q).1
  have hge := char2_hdet1_ne_zero_implies_sliceRank_ge hne hSR
  omega

end StrongUSPCapacityBound
end Post2026PnP
