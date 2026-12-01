import AK3FactorBridgeFirstPackedLinks
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.LabelReplay.Grounding
noncomputable section
set_option maxHeartbeats 1400000

/-- With no cap on d or j, every solution in the supported conjugator family
    passes the exact first Boolean test of the finite lower-bound checker. -/
theorem original_passes_first (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) :
    Shortlist.first (reducedInput w) (packedPower w) = true := by
  let s := runPlan (reducedInput w) (packedPower w % 2) 0 0 Shortlist.gates0
  let v := fun i : Nat => code (slot s i)
  let ps := [(v 57,v 61),(v 92,v 95),(v 134,v 138),(v 150,v 153)]
  obtain ⟨a,ha⟩ := low_in_codes d 2
  obtain ⟨b,hb⟩ := low_in_codes d 4
  obtain ⟨c,hc⟩ := low_in_codes d 6
  obtain ⟨z,hz⟩ := low_in_codes d 7
  have equ := first_original_return j d w sol
  change Returns (decodedPairs ps) (actualLow d 2) (actualLow d 2) at equ
  have exact_rows : decodedPairs ps =
      [2,4,6,7].map (coeffPair (liftedInput w) (inputRegs w)) :=
    first_pairs_coefficients w
  have getPair (k : Nat) (i : Nat) (h : ([2,4,6,7] : List Nat)[k]? = some i) :
      (decodedPairs ps)[k]? = some (coeffPair (liftedInput w) (inputRegs w) i) := by
    rw [exact_rows,List.getElem?_map,h]
    rfl
  have h0 := getPair 0 2 rfl
  have h1 := getPair 1 4 rfl
  have h2 := getPair 2 6 rfl
  have h3 := getPair 3 7 rfl
  have e0 := first_solution_equations j d w sol 2 4 (by decide) (by decide +kernel) (by decide +kernel)
  have e1 := first_solution_equations j d w sol 4 6 (by decide) (by decide +kernel) (by decide +kernel)
  have e2 := first_solution_equations j d w sol 6 7 (by decide) (by decide +kernel) (by decide +kernel)
  have e3 := first_solution_equations j d w sol 7 2 (by decide) (by decide +kernel) (by decide +kernel)
  change some (decode (v 57),decode (v 61)) = _ at h0
  change some (decode (v 92),decode (v 95)) = _ at h1
  change some (decode (v 134),decode (v 138)) = _ at h2
  change some (decode (v 150),decode (v 153)) = _ at h3
  dsimp only at e0 e1 e2 e3
  rw [← Option.some.inj h0,← ha,← hb] at e0
  rw [← Option.some.inj h1,← hb,← hc] at e1
  rw [← Option.some.inj h2,← hc,← hz] at e2
  rw [← Option.some.inj h3,← hz,← ha] at e3
  have r := code_run_4 (v 57) (v 61) (v 92) (v 95) (v 134) (v 138) (v 150) (v 153)
     a b c z e0 e1 e2 e3
  have ln := first_actual_phase_links d
  change Shortlist.testPairs ps Shortlist.links0 = true
  exact check_first_links ps a b c z r.1 r.2
    (by rw [ha,hc]; exact ln.1) (by rw [hb,hz]; exact ln.2)

#print axioms original_passes_first
end
end AK3.FactorBridge
