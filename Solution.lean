module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.GeomSum

public section

/-!
# Proved solution

Ported from Sovereign-Mohawk-Proto commit
f82edc86a26ccbbb77a1bfb029ad7ea514854934
(`proofs/LeanFormalization/Theorem1BFT.lean`, `ProtocolSafety.lean`, and
`theorem4_union_bound` from `Theorem4ChernoffBounds.lean`), with the
namespace renamed and the module header added. Statements are unchanged.
-/

namespace MultiKrumCounterexample

/-- A hierarchical aggregation tree: `leaf` is one node, tagged Byzantine or
    honest; `node` aggregates a list of children. -/
inductive HTree where
  | leaf (byzantine : Bool)
  | node (children : List HTree)

/-- Total leaf count and safe-credited leaf weight, computed together by
structural recursion. A leaf contributes total 1 and credited weight 1 iff
honest; a node sums its children's totals, and credits each child its full
leaf count if that child is locally safe (weighted majority holds), else 0.
(Ported from the source's mutual definitions, which Comparator cannot
compare across modules because their generated auxiliaries embed the module
name; values are identical.) -/
noncomputable def HTree.totalAndSafeWeight (t : HTree) : Nat × Nat :=
  HTree.rec (motive_1 := fun _ => Nat × Nat) (motive_2 := fun _ => Nat × Nat)
    (fun b => (1, if b then 0 else 1))
    (fun _ ih => ih)
    (0, 0)
    (fun _ _ ihHead ihTail =>
      (ihHead.1 + ihTail.1,
        (if 2 * ihHead.2 > ihHead.1 then ihHead.1 else 0) + ihTail.2))
    t

/-- Total leaf count in the subtree. -/
noncomputable def HTree.totalLeaves (t : HTree) : Nat := t.totalAndSafeWeight.1

/-- True (ground-truth) count of Byzantine leaves in the subtree. -/
noncomputable def HTree.byzantineLeaves (t : HTree) : Nat :=
  HTree.rec (motive_1 := fun _ => Nat) (motive_2 := fun _ => Nat)
    (fun b => if b then 1 else 0)
    (fun _ ih => ih)
    0
    (fun _ _ ihHead ihTail => ihHead + ihTail)
    t

/-- Leaf-weight credited by a parent applying the weighted local-majority
rule (see `totalAndSafeWeight`). -/
noncomputable def HTree.safeLeafWeight (t : HTree) : Nat := t.totalAndSafeWeight.2

/-- A subtree is "safe" iff its safe-credited leaf-weight is a strict
    majority of its total leaf-weight — the recursive, weighted local
    honest-majority guard. -/
def HTree.safe (t : HTree) : Prop := 2 * t.safeLeafWeight > t.totalLeaves

/-- Counterexample witnesses. `A`: 3 leaves, 1 Byzantine (locally safe:
    2/3 honest). `B`: 2 leaves, both Byzantine (locally unsafe). `Root`:
    parent of `A` and `B`. -/
def hierarchical_counterexample_A : HTree := .node [.leaf false, .leaf false, .leaf true]
def hierarchical_counterexample_B : HTree := .node [.leaf true, .leaf true]
def hierarchical_counterexample_Root : HTree :=
  .node [hierarchical_counterexample_A, hierarchical_counterexample_B]

/-- The honest safety predicate, stated about the actual leaf counts rather
than the credited leaf weight `HTree.safe` uses. -/
def HTree.fractionSafe (t : HTree) : Prop := 2 * t.byzantineLeaves < t.totalLeaves

/-- Exact tail probability that a Binomial(n,p) count is at least `k`. -/
def binomialTail (n k : ℕ) (p : ℚ) : ℚ :=
  ∑ i ∈ Finset.Icc k n, (n.choose i : ℚ) * p ^ i * (1 - p) ^ (n - i)

/-- Chernoff-style exponential-moment bound on the binomial tail, using an
    arbitrary rational base `z ≥ 1` in place of `e^t`. -/
def chernoffBoundZ (n k : ℕ) (p z : ℚ) : ℚ := (1 - p + p * z) ^ n / z ^ k


/-- The Multi-Krum guard threshold: Go's `MultiKrumSelect`
(`internal/multikrum.go`) refuses to run when `n ≤ 2f + 2`. For a committee of
size `c`, the precondition therefore fails iff the realized Byzantine count is
at least `guardThreshold c = (c-1)/2`. -/
def guardThreshold (c : ℕ) : ℕ := (c - 1) / 2

theorem hierarchical_counterexample_A_safe : hierarchical_counterexample_A.safe := by
  unfold HTree.safe; decide

theorem hierarchical_counterexample_B_not_safe : ¬ hierarchical_counterexample_B.safe := by
  unfold HTree.safe; decide

/-- `Root`'s weighted local-majority guard holds (its safe child `A`'s
    leaf-weight of 3 exceeds unsafe child `B`'s leaf-weight of 2). -/
theorem hierarchical_counterexample_Root_safe : hierarchical_counterexample_Root.safe := by
  unfold HTree.safe; decide

/-- THE COUNTEREXAMPLE: despite `Root.safe` holding, `Root` is 60% Byzantine
    (3 of 5 leaves) — the natural deterministic hierarchical composition
    theorem (`t.safe → 2 * t.byzantineLeaves < t.totalLeaves`) is false. -/
theorem hierarchical_composition_counterexample :
    hierarchical_counterexample_Root.safe ∧
    ¬ (2 * hierarchical_counterexample_Root.byzantineLeaves
        < hierarchical_counterexample_Root.totalLeaves) := by
  refine ⟨hierarchical_counterexample_Root_safe, ?_⟩
  unfold hierarchical_counterexample_Root hierarchical_counterexample_A
    hierarchical_counterexample_B
  decide


/-- **The corrected composition theorem.** If every child of a node has an
honest majority by actual count, then so does the node.

This is precisely what `HTree.safe` fails to give: `safe` credits a passing
child its full leaf weight, so a child at 49% Byzantine contributes as much
weight as a child at 0%, and the parent can be 60% Byzantine while every child
passes. `fractionSafe` is a statement about counts, and strict inequalities
sum. The nonempty hypothesis is needed only because the empty node has no
leaves and so is trivially not safe. -/
theorem HTree.fractionSafe_node_of_forall (cs : List HTree) (hcs : cs ≠ [])
    (h : ∀ c ∈ cs, fractionSafe c) : fractionSafe (.node cs) := by
  unfold fractionSafe
  induction cs with
  | nil => exact absurd rfl hcs
  | cons c rest ih =>
      have h' : fractionSafe c ∧ ∀ c ∈ rest, fractionSafe c := by simpa using h
      obtain ⟨hc, hrest⟩ := h'
      unfold fractionSafe at hc
      have hrest' : ∀ c ∈ rest, fractionSafe c := hrest
      have hsum : 2 * (c.byzantineLeaves + (HTree.node rest).byzantineLeaves)
          < c.totalLeaves + (HTree.node rest).totalLeaves := by
        by_cases hrestnil : rest = []
        · subst hrestnil
          simpa [HTree.byzantineLeaves, HTree.totalLeaves, HTree.totalAndSafeWeight] using hc
        · have ih' := ih hrestnil hrest'
          unfold fractionSafe at ih'
          omega
      simpa [HTree.byzantineLeaves, HTree.totalLeaves, HTree.totalAndSafeWeight] using hsum


/-- The tail is a sub-sum of the full binomial expansion (which sums to `1`
    via the binomial theorem), so it never exceeds `1` — needed to feed
    `binomialTail` into `union_bound`'s `p i ≤ 1` hypothesis below. -/
theorem binomialTail_le_one (n k : ℕ) (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialTail n k p ≤ 1 := by
  have hsub : Finset.Icc k n ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]; omega
  have hextend : binomialTail n k p
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * p ^ i * (1 - p) ^ (n - i) := by
    unfold binomialTail
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    have h1 : (0 : ℚ) ≤ p ^ i := pow_nonneg hp0 i
    have h2 : (0 : ℚ) ≤ (1 - p) ^ (n - i) := pow_nonneg (by linarith) _
    positivity
  have hbin : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
    have hb := add_pow p (1 - p) n
    calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * p ^ j * (1 - p) ^ (n - j)
        = ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℚ) := by
          apply Finset.sum_congr rfl; intro j _; ring
      _ = (p + (1 - p)) ^ n := hb.symm
      _ = 1 := by simp
  rw [hbin] at hextend
  exact hextend

theorem union_bound (n : Nat) (p : Nat → ℚ)
    (h_bounds : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    1 - ∏ i ∈ Finset.range n, (1 - p i) ≤ ∑ i ∈ Finset.range n, p i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hpn := h_bounds n
      have h1pn : (0 : ℚ) ≤ 1 - p n := by linarith [hpn.2]
      have hsum_nonneg : (0 : ℚ) ≤ ∑ i ∈ Finset.range n, p i :=
        Finset.sum_nonneg (fun i _ => (h_bounds i).1)
      have ih'' : 1 - ∑ i ∈ Finset.range n, p i ≤ ∏ i ∈ Finset.range n, (1 - p i) := by linarith
      have hstep : (1 - p n) * (1 - ∑ i ∈ Finset.range n, p i)
          ≤ (1 - p n) * ∏ i ∈ Finset.range n, (1 - p i) :=
        mul_le_mul_of_nonneg_left ih'' h1pn
      nlinarith [hstep, hpn.1, hpn.2, hsum_nonneg, mul_nonneg hpn.1 hsum_nonneg]


/-- `P(X≥k) ≤ (1-p+pz)ⁿ / zᵏ` for any base `z ≥ 1`. Proved by the same
    weighted-extension argument as `binomial_markov` (`zᵏ ≤ zⁱ` for `i ≥ k`
    replacing `k ≤ i`), then the binomial theorem collapses the extended
    sum to `(pz + (1-p))ⁿ` exactly as it does in `binomial_mean`. -/
theorem binomialTail_le_chernoffBoundZ (n k : ℕ) (p z : ℚ) (hz : 1 ≤ z)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialTail n k p ≤ chernoffBoundZ n k p z := by
  have hzpos : (0 : ℚ) < z := by linarith
  have hzkpos : (0 : ℚ) < z ^ k := by positivity
  rw [chernoffBoundZ, le_div_iff₀ hzkpos]
  have hkbound : z ^ k * binomialTail n k p
      ≤ ∑ i ∈ Finset.Icc k n, z ^ i * ((n.choose i : ℚ) * p ^ i * (1 - p) ^ (n - i)) := by
    unfold binomialTail
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hik : z ^ k ≤ z ^ i := pow_le_pow_right₀ hz hi.1
    have hterm_nonneg : (0 : ℚ) ≤ (n.choose i : ℚ) * p ^ i * (1 - p) ^ (n - i) := by
      have h1 : (0 : ℚ) ≤ p ^ i := pow_nonneg hp0 i
      have h2 : (0 : ℚ) ≤ (1 - p) ^ (n - i) := pow_nonneg (by linarith) _
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hik hterm_nonneg]
  have hsub : Finset.Icc k n ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    simp only [Finset.mem_range]; omega
  have hextend : (∑ i ∈ Finset.Icc k n, z ^ i * ((n.choose i : ℚ) * p ^ i * (1 - p) ^ (n - i)))
      ≤ ∑ i ∈ Finset.range (n + 1), z ^ i * ((n.choose i : ℚ) * p ^ i * (1 - p) ^ (n - i)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i _ _
    have h1 : (0 : ℚ) ≤ p ^ i := pow_nonneg hp0 i
    have h2 : (0 : ℚ) ≤ (1 - p) ^ (n - i) := pow_nonneg (by linarith) _
    have h3 : (0 : ℚ) ≤ z ^ i := pow_nonneg (by linarith) _
    positivity
  have hbin : ∑ i ∈ Finset.range (n + 1), z ^ i * ((n.choose i : ℚ) * p ^ i * (1 - p) ^ (n - i))
      = (1 - p + p * z) ^ n := by
    have hb := add_pow (p * z) (1 - p) n
    calc ∑ i ∈ Finset.range (n + 1), z ^ i * ((n.choose i : ℚ) * p ^ i * (1 - p) ^ (n - i))
        = ∑ i ∈ Finset.range (n + 1), (p * z) ^ i * (1 - p) ^ (n - i) * (n.choose i : ℚ) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = (p * z + (1 - p)) ^ n := hb.symm
      _ = (1 - p + p * z) ^ n := by ring
  rw [hbin] at hextend
  linarith [hkbound, hextend]

/-- Same union-bound composition as `probabilistic_hierarchical_bound`, but
    using the Chernoff bound instead of Markov's — the only change is which
    per-committee bound gets unioned across `T` committees. -/
theorem chernoff_hierarchical_bound
    (T c k : ℕ) (p z : ℚ) (hz : 1 ≤ z) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (1 - binomialTail c k p) ^ T ≤ (T : ℚ) * chernoffBoundZ c k p z := by
  have hnn : 0 ≤ binomialTail c k p := by
    unfold binomialTail
    apply Finset.sum_nonneg
    intro i _
    have h1 : (0 : ℚ) ≤ p ^ i := pow_nonneg hp0 i
    have h2 : (0 : ℚ) ≤ (1 - p) ^ (c - i) := pow_nonneg (by linarith) _
    positivity
  have hle1 : binomialTail c k p ≤ 1 := binomialTail_le_one c k p hp0 hp1
  have hub := union_bound T (fun _ => binomialTail c k p) (fun _ => ⟨hnn, hle1⟩)
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hub
  have hchernoff : binomialTail c k p ≤ chernoffBoundZ c k p z :=
    binomialTail_le_chernoffBoundZ c k p z hz hp0 hp1
  calc 1 - (1 - binomialTail c k p) ^ T ≤ (T : ℚ) * binomialTail c k p := hub
    _ ≤ (T : ℚ) * chernoffBoundZ c k p z := mul_le_mul_of_nonneg_left hchernoff (by positivity)

/-- The Chernoff bound at base `z = 2` is astronomically small at Sovereign-
    Mohawk's committee scale (`c = 50,000`, `k = 25,000` majority threshold,
    `p = 0.1` global Byzantine rate).

    **Proof technique — no `native_decide`.** Unfolded, the goal is
    `(11/10)^50000 / 2^25000 ≤ 1/10^1000`. Both sides are `1000`th powers:
    `(11/10)^50000 / 2^25000 = ((11/10)^50 / 2^25)^1000` and
    `1/10^1000 = (1/10)^1000`, so by `pow_le_pow_iff_left₀` it suffices to
    show `(11/10)^50 / 2^25 ≤ 1/10`. Writing `(11/10)^50 = 11^50 / 10^50` and
    `10^50 = 2^50 * 5^50`, that is `11^50 / (2^75 * 5^50) ≤ 1/10`, i.e.
    `11^50 ≤ 2^74 * 5^49` — a comparison of a 53-digit and a 57-digit integer
    that `norm_num` decides outright. The previous revision closed this with
    `native_decide` on the unfolded ~5000-digit rationals; the exponent
    reduction below removes that toolchain trust, so the entire development
    is kernel-checked. -/
theorem chernoffBoundZ_deployment_scale_tiny :
    chernoffBoundZ 50000 25000 (1/10 : ℚ) 2 ≤ 1 / 10 ^ 1000 := by
  unfold chernoffBoundZ
  have hbase : (1 - 1/10 + (1/10 : ℚ) * 2) = 11/10 := by norm_num
  rw [hbase]
  rw [show (50000 : ℕ) = 50 * 1000 by norm_num,
      show (25000 : ℕ) = 25 * 1000 by norm_num]
  rw [pow_mul, pow_mul, ← div_pow]
  rw [show (1 : ℚ) / 10 ^ 1000 = (1/10) ^ 1000 by norm_num [div_pow]]
  rw [pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)]
  -- It remains to show `(11/10)^50 / 2^25 ≤ 1/10`.
  have hkey : (11 : ℚ) ^ 50 ≤ 2 ^ 74 * 5 ^ 49 := by norm_num
  have h1 : (11/10 : ℚ)^50 / 2^25 = 11^50 / (2^75 * 5^50) := by
    rw [div_pow, div_div]
    have h10 : (10 : ℚ) ^ 50 = 2^50 * 5^50 := by
      rw [show (10 : ℚ) = 2 * 5 by norm_num, mul_pow]
    rw [h10]
    ring
  rw [h1]
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2^75 * 5^50)]
  ring_nf
  norm_num


/-- `guardThreshold` is exactly the failure threshold of the runtime's
precondition: `c ≤ 2f + 2` iff `guardThreshold c ≤ f`. -/
theorem guardThreshold_correct (c f : ℕ) :
    c ≤ 2 * f + 2 ↔ guardThreshold c ≤ f := by
  unfold guardThreshold
  have h2 : (0 : ℕ) < 2 := by norm_num
  have hdiv : (c - 1) / 2 ≤ f ↔ c - 1 < 2 * (f + 1) := by
    have hlt : (c - 1) / 2 < f + 1 ↔ c - 1 < 2 * (f + 1) := by
      simpa [mul_comm] using
        (Nat.div_lt_iff_lt_mul (k := 2) (x := c - 1) (y := f + 1) h2)
    rw [← hlt]
    omega
  rw [hdiv]
  omega

/-- **Probabilistic protocol safety.** Under the stated i.i.d. Bernoulli
network model with Byzantine rate `p`, the probability that any of `T`
committees of size `c` violates the runtime's `n > 2f + 2` precondition is at
most `T * chernoffBoundZ c (guardThreshold c) p z`.

This is a direct specialization of `chernoff_hierarchical_bound` to the
threshold the runtime actually checks; the content is the identification
`guardThreshold c` = the precondition's failure point, proved by
`guardThreshold_correct`. -/
theorem multikrum_guard_failure_prob (T c : ℕ) (p z : ℚ)
    (hz : 1 ≤ z) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - (1 - binomialTail c (guardThreshold c) p) ^ T
      ≤ (T : ℚ) * chernoffBoundZ c (guardThreshold c) p z :=
  chernoff_hierarchical_bound T c (guardThreshold c) p z hz hp0 hp1

/-- Concrete deployment-scale instance: 200 committees of 50,000 nodes at a 10%
Byzantine rate. At that committee size the runtime's precondition
`n > 2f + 2` fails once the realized Byzantine count reaches
`guardThreshold 50000 = 24999`, so this is the probability that **any**
committee refuses to run Multi-Krum. The bound is `400/10^1000` — twice the
`200/10^1000` of `chernoff_hierarchical_bound_deployment_scale`, because the
guard threshold `24999` is one below the majority-breaking `25000` that
instance uses. -/
theorem multikrum_guard_failure_deployment_scale :
    1 - (1 - binomialTail 50000 (guardThreshold 50000) (1/10 : ℚ)) ^ 200
      ≤ (400 : ℚ) / 10 ^ 1000 := by
  have hgt : guardThreshold 50000 = 24999 := by
    unfold guardThreshold
    norm_num
  rw [hgt]
  have hchernoff : binomialTail 50000 24999 (1/10 : ℚ)
      ≤ chernoffBoundZ 50000 24999 (1/10 : ℚ) 2 :=
    binomialTail_le_chernoffBoundZ 50000 24999 (1/10 : ℚ) 2
      (by norm_num) (by norm_num) (by norm_num)
  have htiny : chernoffBoundZ 50000 24999 (1/10 : ℚ) 2 ≤ 2 / 10 ^ 1000 := by
    have h := chernoffBoundZ_deployment_scale_tiny
    have hratio : chernoffBoundZ 50000 24999 (1/10 : ℚ) 2
        = 2 * chernoffBoundZ 50000 25000 (1/10 : ℚ) 2 := by
      unfold chernoffBoundZ
      set_option exponentiation.threshold 200000 in
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have h2k : (2:ℚ) ^ 25000 = 2 * 2 ^ 24999 := by
        rw [show (25000:ℕ) = 24999 + 1 from by norm_num, pow_succ']
      rw [h2k]
      ring_nf
    rw [hratio]
    have h2 : 2 * chernoffBoundZ 50000 25000 (1/10 : ℚ) 2 ≤ 2 * (1 / 10 ^ 1000) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    calc 2 * chernoffBoundZ 50000 25000 (1/10 : ℚ) 2 ≤ 2 * (1 / 10 ^ 1000) := h2
      _ = 2 / 10 ^ 1000 := by ring
  have hub := chernoff_hierarchical_bound 200 50000 24999 (1/10 : ℚ) 2
    (by norm_num) (by norm_num) (by norm_num)
  calc 1 - (1 - binomialTail 50000 24999 (1/10 : ℚ)) ^ 200
      ≤ (200 : ℚ) * chernoffBoundZ 50000 24999 (1/10 : ℚ) 2 := hub
    _ ≤ (200 : ℚ) * (2 / 10 ^ 1000) := by nlinarith [htiny]
    _ = (400 : ℚ) / 10 ^ 1000 := by ring

end MultiKrumCounterexample
