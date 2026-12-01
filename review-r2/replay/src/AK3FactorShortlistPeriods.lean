import AK3FactorShortlistCoverage

namespace AK3.FactorLower.Shortlist
open AK3.FactorWitness

def middleBases (gs : List Gate) : List Nat :=
  (gs.filterMap fun (k,i,_,_) => if k = 3 then some i else none).eraseDups

def powCheck (gs : List Gate) (m r : Nat) : Bool :=
  (middleBases gs).all fun i => twoPower (code i) r == twoPower (code i) (r%m)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

theorem period_first (r : Fin 30) : powCheck gates0 2 r.val = true := by
  fin_cases r <;> decide +kernel
theorem period_second (r : Fin 30) : powCheck gates1 6 r.val = true := by
  fin_cases r <;> decide +kernel

private theorem run_period (w : List Int) (r n : Nat) (gs : List Gate)
    (h : ∀ g ∈ gs, g.1 = 3 → twoPower (code g.2.1) r = twoPower (code g.2.1) n)
    (i s : Nat) : runPlan w r i s gs = runPlan w n i s gs := by
  induction gs generalizing i s with
  | nil => rfl
  | cons g gs ih =>
    have hg : planValue w r s g = planValue w n s g := by
      rcases g with ⟨k,a,b,t⟩
      simp only [planValue]
      split_ifs with h0 h1 h2 h3 <;>
        first | rfl | rw [h (k,a,b,t) List.mem_cons_self h3]
    simp only [runPlan,hg]
    apply ih
    intro g hg h3
    exact h g (List.mem_cons_of_mem _ hg) h3

private theorem test_period (w : List Int) (r m : Nat) (gs : List Gate) (rs : List Root)
    (ls : List Link) (h : powCheck gs m r = true) : test w r gs rs ls = test w (r%m) gs rs ls := by
  have eqRun : runPlan w r 0 0 gs = runPlan w (r%m) 0 0 gs := by
    apply run_period
    intro g hg h3
    apply beq_iff_eq.mp
    apply List.all_eq_true.mp h
    apply List.mem_eraseDups.mpr
    apply List.mem_filterMap.mpr
    exact ⟨g,hg,by rcases g with ⟨k,a,b,t⟩; simp_all⟩
  simp only [test,readPairs,eqRun]

theorem first_eq_full (w : List Int) (r : Fin 30) :
    first w r.val = test w r.val gates0 roots0 links0 :=
  (test_period w r.val 2 gates0 roots0 links0 (period_first r)).symm

theorem second_eq_full (w : List Int) (r : Fin 30) :
    second w r.val = test w r.val gates1 roots1 links1 :=
  (test_period w r.val 6 gates1 roots1 links1 (period_second r)).symm

#print axioms first_eq_full
#print axioms second_eq_full
end AK3.FactorLower.Shortlist
