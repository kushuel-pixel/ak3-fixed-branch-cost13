import AK3FactorBridgeRead
import AK3FactorBridgeLinkData

namespace AK3.FactorBridge
open AK3.FactorWitness
open AK3.LabelReplay.Grounding
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

abbrev ActIdx := Fin linkPermutations.size
def aidx (k : Nat) : ActIdx := ⟨k % linkPermutations.size, Nat.mod_lt _ (by decide)⟩
def rawAct (k : ActIdx) := linkPermutations[k.val]
private theorem all_left (k : ActIdx) : ∀ i : Fin 5, (rawAct k).2 ((rawAct k).1 i) = i := by
  fin_cases k <;> decide +kernel
private theorem all_right (k : ActIdx) : ∀ i : Fin 5, (rawAct k).1 ((rawAct k).2 i) = i := by
  fin_cases k <;> decide +kernel

def act (k : Nat) : Perm5 :=
  ⟨(rawAct (aidx k)).1,(rawAct (aidx k)).2,all_left (aidx k),all_right (aidx k)⟩

def checkLink (ijk : Nat × Nat × Nat) : Bool :=
  let (i,j,k) := ijk
  let v := rawAct (aidx k)
  (List.finRange 8).all fun s =>
    (List.finRange 5).all fun t =>
      p (tuple j s) t == v.1 (p (tuple i s) (v.2 t))

theorem checkLink_sound (i j k : Nat) (ok : checkLink (i,j,k) = true)
    (w : B) :
    liftArray (tuple j) w = act k * liftArray (tuple i) w * (act k)⁻¹ := by
  apply residual_free_word_conjugate_read
  intro s
  apply Equiv.ext
  intro t
  change p (tuple j s) t = (rawAct (aidx k)).1 (p (tuple i s) ((rawAct (aidx k)).2 t))
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ok s (List.mem_finRange s)) t (List.mem_finRange t))

def inspectLinks (j : Nat) : Bool := (sourceLinks[j]?.getD []).all checkLink

theorem allLinkChecks (j : Nat) (hj : j < 6) : inspectLinks j = true := by
  interval_cases j <;> decide +kernel

theorem all_same_word_links (i j k : Nat) (h : (i,j,k) ∈ sourceLinks.flatten) (w : B) :
    liftArray (tuple j) w = act k * liftArray (tuple i) w * (act k)⁻¹ := by
  obtain ⟨xs,hx,he⟩ := List.mem_flatten.mp h
  obtain ⟨n,hn,hget⟩ := List.mem_iff_getElem.mp hx
  have ht : n < 6 := hn
  have hm : sourceLinks[n]?.getD [] = xs := by simp [hn,hget]
  have hc := allLinkChecks n ht
  unfold inspectLinks at hc
  rw [hm] at hc
  exact checkLink_sound i j k (List.all_eq_true.mp hc (i,j,k) he) w

#print axioms all_same_word_links
end
end AK3.FactorBridge
