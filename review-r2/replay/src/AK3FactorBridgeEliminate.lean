import AK3FactorBridgeShape

namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 10000000

private theorem all_shapes : (List.range bridgeRouteCount).all shape = true := by decide +kernel
theorem shape_at (i : Nat) (hi : i < bridgeRouteCount) : shape i = true :=
  List.all_eq_true.mp all_shapes i (List.mem_range.mpr hi)

private def edgeAtRow (row : Route) : Perm5 := decode (code row.edge)
def baseTerm (h : B) (v : Nat → Perm5) (row : Route) (pr : Perm5) : Perm5 :=
  edgeAtRow row * pr * (edgeAtRow row)⁻¹ * (knownProd h v row.left.tail)⁻¹

def lowValue (h : B) (v : Nat → Perm5) (i : Nat) : Perm5 :=
  (baseTerm h v (route i) (knownProd h v (route i).right))⁻¹ * knownAt h (route i).here

def lowTable (h : B) : Nat → (Nat → Perm5)
  | 0 => fun _ => 1
  | n+1 => let old := lowTable h n
    Function.update old n (lowValue h old n)

theorem low_solve (j : ℤ) (d h : B) (sol : compareZ j d = target h)
    (i : Nat) (hi : i < bridgeRouteCount) (hc : (route i).cross = 8)
    (v : Nat → Perm5) (hv : lowCorrect d i v) :
    actualLow d i = lowValue h v i := by
  have hs := shape_at i hi
  have e := original_forces_low_equations j d h sol i hi hc
  unfold projectedConstraint at e
  change edgeAtRow (route i) * termProd h (actualLow d) (actualLow d i) (actualLow d i) (route i).right *
    (edgeAtRow (route i))⁻¹ *
    (termProd h (actualLow d) (actualLow d i) (actualLow d i) (route i).left)⁻¹ =
    knownAt h (route i).here at e
  rw [read_low_form d h i hs hc v hv, read_left_form d h i hs v hv] at e
  exact low_row _ _ _ _ _ e

theorem lowTable_correct (j : ℤ) (d h : B) (sol : compareZ j d = target h) :
    ∀ n ≤ bridgeRouteCount, lowCorrect d n (lowTable h n) := by
  intro n
  induction n with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro hn i hi hc
    have hn' : n ≤ bridgeRouteCount := by omega
    have hv := ih hn'
    change actualLow d i = Function.update (lowTable h n) n (lowValue h (lowTable h n) n) i
    by_cases e : i = n
    · subst i
      rw [Function.update_self]
      exact low_solve j d h sol n (by omega) hc (lowTable h n) hv
    · rw [Function.update_of_ne e]
      exact hv i (by omega) hc

def coeffPair (h : B) (v : Nat → Perm5) (i : Nat) : Perm5 × Perm5 :=
  let row := route i
  let a := knownProd h v (pre row)
  let z := knownProd h v (post row)
  let b := baseTerm h v row (a*z)
  let L := b⁻¹ * (edgeAtRow row * a * decode (code (mid row).1))
  (L,L⁻¹*b⁻¹*knownAt h row.here)

/-- After eliminating all earlier rows, each phase gives a binary edge equation. -/
theorem cycle_solve (j : ℤ) (d h : B) (sol : compareZ j d = target h)
    (i next : Nat) (hedge : (i,next) ∈ listedCycleEdges)
    (hi : i < bridgeRouteCount) (hc : (route i).cross ≠ 8)
    (v : Nat → Perm5) (hv : lowCorrect d i v) :
    actualLow d i = (coeffPair h v i).1 * actualLow d next * (coeffPair h v i).2 := by
  have hs := shape_at i hi
  have e := original_forces_cycle_equations j d h sol i next hedge
  change edgeAtRow (route i) * termProd h (actualLow d) (actualLow d i) (actualLow d next) (route i).right *
    (edgeAtRow (route i))⁻¹ *
    (termProd h (actualLow d) (actualLow d i) (actualLow d next) (route i).left)⁻¹ =
    knownAt h (route i).here at e
  rw [read_cycle_form d h i hs hc v hv,read_left_form d h i hs v hv] at e
  exact phase_row _ _ _ _ _ _ _ _ e

private theorem all_edges_live : listedCycleEdges.all (fun (i,_) =>
    decide (i < bridgeRouteCount) && !((route i).cross == 8)) = true := by decide +kernel

/-- Fixed coefficient recipes depending only on the common target conjugator h. -/
theorem original_forces_coefficients (j : ℤ) (d h : B) (sol : compareZ j d = target h)
    (i next : Nat) (he : (i,next) ∈ listedCycleEdges) :
    let c := coeffPair h (lowTable h i) i
    actualLow d i = c.1 * actualLow d next * c.2 := by
  have hl := List.all_eq_true.mp all_edges_live (i,next) he
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hl
  have hc : (route i).cross ≠ 8 := by
    intro eq
    have zz := hl.2
    rw [eq] at zz
    contradiction
  exact cycle_solve j d h sol i next he hl.1 hc _ (lowTable_correct j d h sol i (Nat.le_of_lt hl.1))

#print axioms lowTable_correct
#print axioms original_forces_coefficients
end
end AK3.FactorBridge
