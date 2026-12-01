import AK3FactorBridgeCycleReceiptDone
import AK3FactorBridgeLowFinal
import AK3FactorBridgeFirstReturn

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.LabelReplay.Grounding
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

def cyclesAt (k : Nat) : List Nat := cycleRows[k]?.getD []
def trueCycle (i : Nat) : Bool := decide (i < bridgeRouteCount ∧ (route i).cross ≠ 8)

private theorem liveCycles (k : Nat) (hk : k < 6) :
    (cyclesAt k).all trueCycle = true := by
  interval_cases k <;> decide +kernel

theorem cycle_index_ok {k i : Nat} (hk : k < 6) (hi : i ∈ cyclesAt k) :
    i < bridgeRouteCount ∧ (route i).cross ≠ 8 :=
  of_decide_eq_true (List.all_eq_true.mp (liveCycles k hk) i hi)

def exactPairsFor (w : List Signed) (k : Nat) : List (Perm5 × Perm5) :=
  decodedPairs (Shortlist.readPairs (reducedInput w) (packedPower w) (oldCode k).1 (oldCode k).2.1)

theorem all_cycle_coefficients (w : List Signed) (k : Nat) (hk : k < 6) :
    exactPairsFor w k = (cyclesAt k).map (coeffPair (liftedInput w) (inputRegs w)) := by
  unfold exactPairsFor
  rw [packed_pairs_to_new_ids _ _ _ hk]
  unfold evalPairs newRoots
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have ⟨hb,hc⟩ := cycle_index_ok hk hi
  have h := all_checked_cycles i hb hc _ _ (reduced_input_leaves w)
  exact h.trans (semanticRow_cycle _ _ i (shape_at i hb) hc)

private theorem listed_mem_of_cycle (k : Nat) (hk : k < 6) (x y : Nat)
    (hm : (x,y) ∈ pairList (cyclesAt k)) : (x,y) ∈ listedCycleEdges := by
  apply List.mem_flatMap.mpr
  have bound : cycleRows.length = 6 := rfl
  have h : k < cycleRows.length := by omega
  unfold cyclesAt at hm
  rw [List.getElem?_eq_getElem h,Option.getD_some] at hm
  exact ⟨cycleRows[k],List.getElem_mem h,hm⟩

theorem all_cycle_solution_equations (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) (k : Nat) (hk : k < 6)
    (a b : Nat) (he : (a,b) ∈ pairList (cyclesAt k)) :
    let c := coeffPair (liftedInput w) (inputRegs w) a
    actualLow d a = c.1 * actualLow d b * c.2 := by
  have ha : a ∈ cyclesAt k := (List.of_mem_zip he).1
  have ⟨hb,hc⟩ := cycle_index_ok hk ha
  have low := original_forces_all_low_registers j d w sol
  exact cycle_solve j d _ sol a b (listed_mem_of_cycle k hk a b he) hb hc _
    (fun q hq => low q (by omega))

private theorem zip_returns (v : Nat → Perm5) (c : Nat → Perm5 × Perm5)
    (a : Nat) (rest : List Nat) (z : Nat)
    (eqs : ∀ x y, (x,y) ∈ (a::rest).zip (rest++[z]) → v x = (c x).1 * v y * (c x).2) :
    Returns ((a::rest).map c) (v a) (v z) := by
  induction rest generalizing a with
  | nil =>
    exact ⟨v z, eqs a z (by simp), rfl⟩
  | cons b rest ih =>
    refine ⟨v b, eqs a b (by simp),ih b ?_⟩
    intro x y h
    exact eqs x y (by simp only [List.cons_append,List.zip_cons_cons]; exact List.mem_cons_of_mem _ h)

theorem original_returns_in_all_plans (j : ℤ) (d : B) (w : List Signed)
    (sol : compareZ j d = target (liftedInput w)) (k a : Nat) (rest : List Nat)
    (hk : k < 6) (ha : cyclesAt k = a :: rest) :
    Returns (exactPairsFor w k) (actualLow d a) (actualLow d a) := by
  rw [all_cycle_coefficients w k hk,ha]
  apply zip_returns
  intro x y h
  apply all_cycle_solution_equations j d w sol k hk x y
  rw [ha]
  exact h

#print axioms all_cycle_coefficients
#print axioms original_returns_in_all_plans
end
end AK3.FactorBridge
