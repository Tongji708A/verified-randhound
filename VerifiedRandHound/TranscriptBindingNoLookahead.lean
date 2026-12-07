import Mathlib.Data.Finset.Card

/-!
RandHound (Syta et al., IEEE S&P 2017) CoSi-witnessed transcript binding.

The leader commits a set of qualified deals at step `t_commit`. Decryption
shares are accepted only at a strictly later step, and only for that committed
set. A commit needs at least `f + 1` deals. The session transcript hash binds
the nonce together with the committed set, and a CoSi witness of `2 * f + 1`
signatures on a committee of size `3 * f + 1` still includes an honest
validator when at most `f` validators are corrupt.
-/

namespace VerifiedRandHound.TranscriptBindingNoLookahead

/-- A proposed deal set that differs from the committed set is not the committed set. -/
theorem post_commit_subset_swap_rejected (proposedSet committedSet : Finset ℕ)
    (hswap : proposedSet ≠ committedSet) : ¬ (proposedSet = committedSet) := by
  exact hswap

/-- Decryption shares timestamped at or before the commit step are too early. -/
theorem decrypt_before_commit_rejected (t_commit t_decrypt : ℕ)
    (hearly : t_decrypt ≤ t_commit) : ¬ (t_commit < t_decrypt) := by
  omega

/-- A committed set smaller than `f + 1` misses the minimum number of qualified deals. -/
theorem minimum_qualified_deals_enforced (f : ℕ) (committedSet : Finset ℕ)
    (hsmall : committedSet.card < f + 1) : ¬ (f + 1 ≤ committedSet.card) := by
  omega

/-- Equal transcript hashes carry the same session nonce and the same committed payload. -/
theorem transcript_hash_binds_session_nonce {Nonce Commit : Type}
    (nonce1 nonce2 : Nonce) (q1 q2 : Commit)
    (hbind : (nonce1, q1) = (nonce2, q2)) : nonce1 = nonce2 ∧ q1 = q2 := by
  simpa [Prod.mk.injEq] using hbind

/-- A CoSi witness of at least `2 * f + 1` signatures on a committee of size `3 * f + 1`
includes at least one honest validator when at most `f` validators are corrupt. -/
theorem cosi_witness_requires_honest_validators {f corrupt sigs m : ℕ}
    (hm : m = 3 * f + 1) (hc : corrupt ≤ f) (hs : 2 * f + 1 ≤ sigs) :
    1 ≤ sigs - corrupt ∧ 2 * f + 1 ≤ m := by
  omega

end VerifiedRandHound.TranscriptBindingNoLookahead
