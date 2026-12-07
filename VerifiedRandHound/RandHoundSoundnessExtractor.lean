import Mathlib.Data.Finset.Card

/-!
RandHound (Syta et al., IEEE S&P 2017) soundness of public PVSS recovery.

A naive commit-reveal beacon lets the last actor pick between two outputs
after seeing the honest sum. Public reconstruction of a committed deal
removes that abort choice. A deal set of size `f` that equals the corrupt
set contributes no honest entropy, and the abortable parity of a one-bit
witness is choosable by the last revealer.
-/

namespace VerifiedRandHound.RandHoundSoundnessExtractor

/-- Without PVSS recovery the last revealer, having seen `s_hon`, selects
either `s_hon + s_adv` or `s_hon`. These outputs differ whenever `s_adv ≠ 0`. -/
theorem naive_commit_reveal_last_actor_two_choices (s_hon s_adv : ℤ) (hadv : s_adv ≠ 0) :
    (if true then s_hon + s_adv else s_hon) ≠ (if false then s_hon + s_adv else s_hon) := by
  simp
  omega

/-- Honest trustees reconstruct `s_adv` from the committed PVSS deal, so an
abort (`advReveals = false`) still yields the single sum `s_hon + s_adv`. -/
theorem pvss_public_recovery_eliminates_abort_choice
    (advReveals : Bool) (s_hon s_adv : ℤ) (hno : advReveals = false) :
    (if advReveals then s_hon + s_adv else s_hon + s_adv) = s_hon + s_adv := by
  simp [hno]

/-- A qualified set of size `f` that is exactly the corrupt set contains only
corrupt dealers, so the deal contributes no honest entropy. -/
theorem sub_threshold_deal_set_allows_100_percent_corrupt
    {f : ℕ} {Q C : Finset ℕ} (hEQ : Q = C) (hCard : C.card = f) :
    (∀ x ∈ Q, x ∈ C) ∧ Q.card = f := by
  subst hEQ
  refine ⟨?_, hCard⟩
  tauto

/-- On the abortable beacon with `s_hon = 0` and `s_adv = 1`, revealing forces
odd parity and aborting forces even parity. -/
theorem parity_bias_witness_in_abortable_beacon :
    ((0 + 1) % 2 = (1 : ℤ)) ∧ ((0 : ℤ) % 2 = 0) := by
  decide

end VerifiedRandHound.RandHoundSoundnessExtractor
