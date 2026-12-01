import AK3FactorBridgePackedReplay
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower
noncomputable section
set_option maxRecDepth 35000
set_option maxHeartbeats 2500000

def periodGate (p : Nat) (g : Gate4) : Bool :=
  if g.1 = 3 then twoPower (code g.2.1) p == code 0 else true

theorem period_power (p n : Nat) (q : Perm5) (h : q ^ p = 1) :
    q ^ n = q ^ (n % p) := by
  calc
    q ^ n = q ^ (n % p + p * (n / p)) :=
      congrArg (fun z : Nat => q ^ z) (Nat.mod_add_div n p).symm
    _ = q ^ (n % p) := by rw [pow_add,pow_mul,h,one_pow,mul_one]

private theorem period_value (w : List Int) (n p : Nat) (s : Array Perm5) (g : Gate4)
    (check : periodGate p g = true) :
    groupValue w n s g = groupValue w (n%p) s g := by
  rcases g with ⟨k,a,b,c⟩
  by_cases h : k = 3
  · subst k
    have hh : twoPower (code a) p = code 0 := by
      simpa only [periodGate,ite_true,beq_iff_eq] using check
    have hz : decode (code a) ^ p = 1 := by
      rw [← decode_twoPower,hh]
      exact decode_one
    have he := period_power p n (decode (code a)) hz
    simp only [groupValue,show ¬ (3:Nat)=0 by decide,show ¬ (3:Nat)=1 by decide,
      show ¬ (3:Nat)=2 by decide,ite_false,ite_true,he]
  · simp only [groupValue,ite_eq_right h]

private theorem period_run (w : List Int) (n p : Nat) (s : Array Perm5) (gs : List Gate4)
    (check : gs.all (periodGate p) = true) :
    groupRun w n s gs = groupRun w (n%p) s gs := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at check
    simp only [groupRun,period_value w n p s g check.1]
    exact ih _ check.2

theorem decodedPairs_period (w : List Int) (n p : Nat) (gs : List Gate4) (rs : List (Nat × Nat))
    (check : gs.all (periodGate p) = true) :
    decodedPairs (Shortlist.readPairs w n gs rs) =
      decodedPairs (Shortlist.readPairs w (n%p) gs rs) := by
  rw [packed_to_legacy,packed_to_legacy]
  -- The interpreter correctness is stated for an explicit group fold.
  unfold legacyPermTerms
  have hs (n : Nat) (s : Array Perm5) :
      gs.foldl (pushPerm (packedEnv w n)) s = groupRun w n s gs := by
    clear check
    induction gs generalizing s with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.foldl_cons,groupRun,ih]
      rfl
  rw [hs,hs,period_run w n p #[] gs check]

private theorem first_period_table : (oldCode 0).1.all (periodGate 2) = true := by decide +kernel
private theorem second_period_table : (oldCode 1).1.all (periodGate 6) = true := by decide +kernel

theorem first_pairs_mod_two (w : List Int) (n : Nat) :
    decodedPairs (Shortlist.readPairs w n (oldCode 0).1 (oldCode 0).2.1) =
      decodedPairs (Shortlist.readPairs w (n%2) Shortlist.gates0 Shortlist.roots0) :=
  decodedPairs_period w n 2 _ _ first_period_table

theorem second_pairs_mod_six (w : List Int) (n : Nat) :
    decodedPairs (Shortlist.readPairs w n (oldCode 1).1 (oldCode 1).2.1) =
      decodedPairs (Shortlist.readPairs w (n%6) Shortlist.gates1 Shortlist.roots1) :=
  decodedPairs_period w n 6 _ _ second_period_table

#print axioms first_pairs_mod_two
#print axioms second_pairs_mod_six
end
end AK3.FactorBridge
