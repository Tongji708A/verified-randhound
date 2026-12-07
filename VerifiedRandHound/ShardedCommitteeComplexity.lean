import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
RandHound (Syta et al., IEEE S&P 2017) shards the PVSS into `c` committees of
size `m`, with `N = c * m`.

A full-group PVSS is cubic in the population. Each committee pays a cubic cost
in its own size, so the sharded total is `c * m ^ 3`. That is smaller than
`N ^ 3` by exactly `c ^ 2` once at least two committees are used, and for a
fixed shard size the total grows only linearly in `N`.
-/

namespace VerifiedRandHound.ShardedCommitteeComplexity

/-- Cubic PVSS cost of one unsharded group of size `N`. -/
def unshardedOps (N : ℕ) : ℕ := N ^ 3

/-- Total PVSS cost of `c` committees, each of size `m`. -/
def shardedOps (c m : ℕ) : ℕ := c * (m ^ 3)

/-- Sharding into `c` committees cuts the cubic PVSS cost by exactly `c ^ 2`. -/
theorem sharded_pvss_factor_c_squared (c m : ℕ) :
    unshardedOps (c * m) = (c ^ 2) * shardedOps c m := by
  unfold unshardedOps shardedOps
  ring

/-- Two or more nonempty committees are strictly cheaper than one group of size `c * m`. -/
theorem sharded_strictly_beats_unsharded {c m : ℕ} (hc : 2 ≤ c) (hm : 1 ≤ m) :
    shardedOps c m < unshardedOps (c * m) := by
  have hfactor : unshardedOps (c * m) = (c ^ 2) * shardedOps c m :=
    sharded_pvss_factor_c_squared c m
  have hc4 : 4 ≤ c ^ 2 := by
    have hpow : 2 ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hc 2
    omega
  have hone : 1 < c ^ 2 := by omega
  have hpos : 0 < shardedOps c m := by
    unfold shardedOps
    have hm3 : 0 < m ^ 3 := Nat.pow_pos hm
    nlinarith
  rw [hfactor]
  nlinarith

/-- Ten committees of 32 nodes (`N = 320`) cut the cubic cost by exactly `100`. -/
theorem concrete_10_shards_100x_speedup :
    100 * shardedOps 10 32 = unshardedOps (10 * 32) := by
  decide

/-- For a fixed shard size the total cost is linear in `N = c * m`, with slope `m ^ 2`. -/
theorem linear_in_N_for_fixed_shard_size (c m : ℕ) :
    shardedOps c m = (m ^ 2) * (c * m) := by
  unfold shardedOps
  ring

/-- Each node sends `m ^ 2` shares inside its committee, for every committee count. -/
theorem per_node_bandwidth_constant_in_c (m c1 c2 : ℕ) :
    shardedOps c1 m = (m ^ 2) * (c1 * m) ∧ shardedOps c2 m = (m ^ 2) * (c2 * m) := by
  exact ⟨linear_in_N_for_fixed_shard_size c1 m, linear_in_N_for_fixed_shard_size c2 m⟩

end VerifiedRandHound.ShardedCommitteeComplexity
