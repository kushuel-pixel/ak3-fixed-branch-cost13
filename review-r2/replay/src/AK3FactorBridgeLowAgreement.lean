import AK3FactorBridgeLowCheck
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.LabelReplay.Grounding
noncomputable section

private theorem known_congr (i : Nat) (xs : List Term) (ok : knownTerms i xs = true)
    (h : B) (v u : Nat → Perm5)
    (ag : ∀ j < i, (route j).cross = 8 → v j = u j) :
    knownProd h v xs = knownProd h u xs :=
  knownProd_congr i xs ok h v u 1 1 ag

theorem lowValue_agree (h : B) (v u : Nat → Perm5) (i : Nat)
    (hs : shape i = true) (hc : (route i).cross = 8)
    (ag : ∀ j < i, (route j).cross = 8 → v j = u j) :
    lowValue h v i = lowValue h u i := by
  obtain ⟨hl,hr⟩ := shape_data i hs
  simp only [hc,beq_self_eq_true,ite_true] at hr
  unfold lowValue baseTerm
  rw [known_congr i _ hl h v u ag, known_congr i _ hr h v u ag]

theorem coeffPair_agree (h : B) (v u : Nat → Perm5) (i : Nat)
    (hs : shape i = true) (hc : (route i).cross ≠ 8)
    (ag : ∀ j < i, (route j).cross = 8 → v j = u j) :
    coeffPair h v i = coeffPair h u i := by
  obtain ⟨hl,hr⟩ := shape_data i hs
  simp only [beq_false_of_ne hc,Bool.false_eq_true,ite_false,Bool.and_eq_true] at hr
  unfold coeffPair baseTerm
  dsimp only
  rw [known_congr i _ hl h v u ag, known_congr i _ hr.1.2 h v u ag,
    known_congr i _ hr.2 h v u ag]

theorem verified_lows_imply_correct (j : ℤ) (d h : B) (sol : compareZ j d = target h)
    (E : LeafEnv) (ok : LeafOK E h) (n : Nat) (hn : n ≤ bridgeRouteCount)
    (verified : ∀ i < n, (route i).cross = 8 → CheckedLow i) :
    lowCorrect d n (regPerm E lowIds) := by
  intro i hi hc
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have lower : lowCorrect d i (regPerm E lowIds) :=
      fun k hk ck => ih k hk (by omega) ck
    have hib : i < bridgeRouteCount := by omega
    have eq1 := low_solve j d h sol i hib hc _ lower
    have eq2 := verified i hi hc E h ok
    rw [semanticRow_low h _ i (shape_at i hib) hc] at eq2
    exact eq1.trans eq2.symm

#print axioms verified_lows_imply_correct
#print axioms coeffPair_agree
end
end AK3.FactorBridge
