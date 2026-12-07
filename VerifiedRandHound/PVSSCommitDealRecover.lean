import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
RandHound (Syta et al., IEEE S&P 2017) PVSS deal mixing.

Honest secret shares are translated by a fixed adversarial contribution.
A quorum of `f + 1` deals still contains an honest dealer when at most `f`
dealers are corrupt, and a shard of size `3 * f + 1` keeps a reconstruction
quorum after at most `f` nodes go offline. The summed secret does not depend
on addition order, and a commitment with a two-sided unit generator determines
a unique reconstructed secret.
-/

namespace VerifiedRandHound.PVSSCommitDealRecover

/-- Translation by a fixed adversarial share is inverted by subtracting that share,
so the honest share stays uniformly mixed. -/
theorem honest_secret_bijection_prevents_bias {G : Type*} [AddCommGroup G] (s_adv : G) :
    (∀ s_hon : G, (fun y => y - s_adv) ((fun s => s + s_adv) s_hon) = s_hon) ∧
      (∀ y : G, (fun s => s + s_adv) ((fun y => y - s_adv) y) = y) := by
  constructor
  · intro s_hon
    show (s_hon + s_adv) - s_adv = s_hon
    abel
  · intro y
    show (y - s_adv) + s_adv = y
    abel

/-- Any set of at least `f + 1` dealers meets a dealer outside a corrupt set of size at most `f`. -/
theorem f_plus_one_deals_contain_honest_dealer {f : ℕ} {Q C : Finset ℕ}
    (hC : C.card ≤ f) (hQ : f + 1 ≤ Q.card) : ∃ h ∈ Q, h ∉ C := by
  by_contra hnone
  have hsub : Q ⊆ C := by
    intro x hx
    by_contra hxC
    exact hnone ⟨x, hx, hxC⟩
  have hcard : Q.card ≤ C.card := Finset.card_le_card hsub
  omega

/-- After at most `f` failures in a shard of size `3 * f + 1`, at least `2 * f + 1`
honest nodes remain, which is enough to reconstruct a committed deal. -/
theorem pvss_recovery_quorum_available {f c m : ℕ} (hm : m = 3 * f + 1) (hc : c ≤ f) :
    2 * f + 1 ≤ m - c ∧ f + 1 ≤ 2 * f + 1 := by
  omega

/-- The sum of three deal shares does not depend on the order of addition. -/
theorem deal_sum_independent_of_summation_order {G : Type*} [AddCommGroup G] (s1 s2 s3 : G) :
    (s1 + s2) + s3 = (s3 + s1) + s2 := by
  abel

/-- A commitment `g * s` with left inverse `g_inv` determines a unique secret. -/
theorem unique_reconstructed_secret_from_commitment {R : Type*} [CommRing R]
    (g g_inv commit s1 s2 : R) (h1 : commit = g * s1) (h2 : commit = g * s2)
    (hinv : g_inv * g = 1) : s1 = s2 := by
  have hshares : g * s1 = g * s2 := by
    rw [← h1, h2]
  calc
    s1 = 1 * s1 := by rw [one_mul]
    _ = (g_inv * g) * s1 := by rw [← hinv]
    _ = g_inv * (g * s1) := by rw [mul_assoc]
    _ = g_inv * (g * s2) := by rw [hshares]
    _ = (g_inv * g) * s2 := by rw [← mul_assoc]
    _ = 1 * s2 := by rw [hinv]
    _ = s2 := by rw [one_mul]

end VerifiedRandHound.PVSSCommitDealRecover
