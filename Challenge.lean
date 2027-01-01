module

public import Mathlib.Tactic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.GeomSum

public section

/-!
# Hierarchical Multi-Krum: credited-weight guard counterexample and Chernoff repair

Statement surface for Palomar registration of hexagon:2701.00815v1
(https://hexagonmath.org/2701.00815v1), ported faithfully from
Sovereign-Mohawk-Proto at commit f82edc86a26ccbbb77a1bfb029ad7ea514854934
(`proofs/LeanFormalization/Theorem1BFT.lean` and `ProtocolSafety.lean`).

`HTree.safe` is the recursive credited-weight guard: a child passing its
local weighted-majority check is credited by its parent with its full leaf
weight, a failing child with zero. The first theorem shows root safety does
not imply a global honest majority (child B fails locally; the root still
passes while 3 of 5 leaves are Byzantine). `HTree.fractionSafe`, stated
about actual Byzantine counts, does compose. The probabilistic theorems are
exact rational bounds in an i.i.d. Bernoulli(p) model: `binomialTail` is
the Binomial tail, bounded by the Chernoff quantity `chernoffBoundZ`, and
at 200 committees of 50,000 with p = 1/10 the probability that any committee
reaches the Multi-Krum precondition threshold `guardThreshold 50000 = 24999`
is at most `400 / 10^1000` in the model. This is not a deployment
guarantee: committee assignment, adaptive corruption, Sybil resistance and
selection safety are not established here.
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

/-- THE COUNTEREXAMPLE: root credited-weight guard passes, yet 3 of 5
leaves are Byzantine. -/
theorem hierarchical_composition_counterexample :
    hierarchical_counterexample_Root.safe ∧
    ¬ (2 * hierarchical_counterexample_Root.byzantineLeaves
        < hierarchical_counterexample_Root.totalLeaves) := by
  sorry

/-- Corrected accounting composes: actual-count honest majority of every
child implies actual-count honest majority of the node. -/
theorem HTree.fractionSafe_node_of_forall (cs : List HTree) (hcs : cs ≠ [])
    (h : ∀ c ∈ cs, fractionSafe c) : fractionSafe (.node cs) := by
  sorry

/-- Chernoff bound: `P(X ≥ k) ≤ (1-p+pz)ⁿ / zᵏ` for any base `z ≥ 1`,
exact rational arithmetic in the i.i.d. Bernoulli(p) model. -/
theorem binomialTail_le_chernoffBoundZ (n k : ℕ) (p z : ℚ) (hz : 1 ≤ z)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomialTail n k p ≤ chernoffBoundZ n k p z := by
  sorry

/-- Deployment-scale instance: 200 committees of 50,000 at p = 1/10, the
model probability that any committee reaches the Multi-Krum precondition
threshold is at most `400 / 10^1000`. Model-conditional, not a deployment
guarantee. -/
theorem multikrum_guard_failure_deployment_scale :
    1 - (1 - binomialTail 50000 (guardThreshold 50000) (1/10 : ℚ)) ^ 200
      ≤ (400 : ℚ) / 10 ^ 1000 := by
  sorry

end MultiKrumCounterexample
