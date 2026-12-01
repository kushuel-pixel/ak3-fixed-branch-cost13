import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix335 : List Int := [6,-1,-6,-1,-6,1]
private def w335_0 : List Int := [1,6,-1,-1,-1,-1,6,-1,-6,-1,-6,1]
private theorem k335_0 : ClosedSkeleton12 w335_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_1 : List Int := [-6,-6,1,6,-1,-1,6,-1,-6,-1,-6,1]
private theorem k335_1 : ClosedSkeleton12 w335_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_2 : List Int := [-1,-1,-6,-1,-6,-1,6,-1,-6,-1,-6,1]
private theorem k335_2 : ClosedSkeleton12 w335_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_3 : List Int := [-1,-1,-6,1,-6,-1,6,-1,-6,-1,-6,1]
private theorem k335_3 : ClosedSkeleton12 w335_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_4 : List Int := [-6,-6,-6,1,6,-1,6,-1,-6,-1,-6,1]
private theorem k335_4 : ClosedSkeleton12 w335_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_5 : List Int := [6,6,6,1,6,-1,6,-1,-6,-1,-6,1]
private theorem k335_5 : ClosedSkeleton12 w335_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_5 28 (by decide +kernel))
private def w335_6 : List Int := [1,-6,-1,6,6,-1,6,-1,-6,-1,-6,1]
private theorem k335_6 : ClosedSkeleton12 w335_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_7 : List Int := [1,-6,1,6,6,-1,6,-1,-6,-1,-6,1]
private theorem k335_7 : ClosedSkeleton12 w335_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_8 : List Int := [-6,1,1,-6,-1,6,6,-1,-6,-1,-6,1]
private theorem k335_8 : ClosedSkeleton12 w335_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_9 : List Int := [1,1,-6,-6,-1,6,6,-1,-6,-1,-6,1]
private theorem k335_9 : ClosedSkeleton12 w335_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w335_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_9 28 (by decide +kernel))
private def w335_10 : List Int := [-1,-6,-6,1,1,6,6,-1,-6,-1,-6,1]
private theorem k335_10 : ClosedSkeleton12 w335_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w335_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w335_10 28 (by decide +kernel))
private def w335_11 : List Int := [-6,1,-6,-1,6,6,6,-1,-6,-1,-6,1]
private theorem k335_11 : ClosedSkeleton12 w335_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w335_12 : List Int := [6,1,-6,1,6,6,6,-1,-6,-1,-6,1]
private theorem k335_12 : ClosedSkeleton12 w335_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket335 : List (List Int) := [w335_0,w335_1,w335_2,w335_3,w335_4,w335_5,w335_6,w335_7,w335_8,w335_9,w335_10,w335_11,w335_12]
private theorem cov335 : dfaShardWords suffix335 6 = bucket335 := by decide +kernel
theorem close335 (v : List Int) (hv : v ∈ dfaShardWords suffix335 6) : ClosedSkeleton12 v := by
  rw [cov335] at hv
  simp only [bucket335,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k335_0
  · exact hv.symm ▸ k335_1
  · exact hv.symm ▸ k335_2
  · exact hv.symm ▸ k335_3
  · exact hv.symm ▸ k335_4
  · exact hv.symm ▸ k335_5
  · exact hv.symm ▸ k335_6
  · exact hv.symm ▸ k335_7
  · exact hv.symm ▸ k335_8
  · exact hv.symm ▸ k335_9
  · exact hv.symm ▸ k335_10
  · exact hv.symm ▸ k335_11
  · exact hv.symm ▸ k335_12
#print axioms close335
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix336 : List Int := [1,1,-6,-1,-6,1]
private def w336_0 : List Int := [-6,-1,-1,-6,1,1,1,1,-6,-1,-6,1]
private theorem k336_0 : ClosedSkeleton12 w336_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_1 : List Int := [6,-1,-6,-1,-6,1,1,1,-6,-1,-6,1]
private theorem k336_1 : ClosedSkeleton12 w336_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w336_1 22 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    right; left
    change testPairs (readPairs w336_1 28 gates3 roots3) links3 = false
    have hp : readPairs w336_1 28 gates3 roots3 = [(code 3,code 56),(code 16,code 59),(code 59,code 6),(code 15,code 17),(code 32,code 6),(code 24,code 11),(code 27,code 45),(code 42,code 11),(code 11,code 28),(code 15,code 54),(code 50,code 28),(code 24,code 41),(code 12,code 20),(code 18,code 41),(code 41,code 37),(code 15,code 21),(code 46,code 37),(code 24,code 59)] := by decide +kernel
    rw [hp] <;> decide +kernel
private def w336_2 : List Int := [6,-1,6,-1,-6,1,1,1,-6,-1,-6,1]
private theorem k336_2 : ClosedSkeleton12 w336_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_3 : List Int := [1,6,-1,-1,6,1,1,1,-6,-1,-6,1]
private theorem k336_3 : ClosedSkeleton12 w336_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_4 : List Int := [-6,-6,1,6,6,1,1,1,-6,-1,-6,1]
private theorem k336_4 : ClosedSkeleton12 w336_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_5 : List Int := [-6,-1,6,6,-1,-6,1,1,-6,-1,-6,1]
private theorem k336_5 : ClosedSkeleton12 w336_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w336_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_5 28 (by decide +kernel))
private def w336_6 : List Int := [1,1,6,1,1,-6,1,1,-6,-1,-6,1]
private theorem k336_6 : ClosedSkeleton12 w336_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_7 : List Int := [-1,6,1,-6,1,-6,1,1,-6,-1,-6,1]
private theorem k336_7 : ClosedSkeleton12 w336_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w336_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_7 28 (by decide +kernel))
private def w336_8 : List Int := [-1,6,1,6,1,-6,1,1,-6,-1,-6,1]
private theorem k336_8 : ClosedSkeleton12 w336_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_9 : List Int := [1,-6,-6,-1,-6,-6,1,1,-6,-1,-6,1]
private theorem k336_9 : ClosedSkeleton12 w336_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_9 28 (by decide +kernel))
private def w336_10 : List Int := [1,-6,-1,-6,-1,6,1,1,-6,-1,-6,1]
private theorem k336_10 : ClosedSkeleton12 w336_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w336_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w336_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w336_10 28 (by decide +kernel))
private def w336_11 : List Int := [1,-6,1,-6,-1,6,1,1,-6,-1,-6,1]
private theorem k336_11 : ClosedSkeleton12 w336_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_12 : List Int := [-1,-1,6,1,1,6,1,1,-6,-1,-6,1]
private theorem k336_12 : ClosedSkeleton12 w336_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_13 : List Int := [6,1,-6,-6,1,6,1,1,-6,-1,-6,1]
private theorem k336_13 : ClosedSkeleton12 w336_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w336_14 : List Int := [-1,-6,-6,-1,6,6,1,1,-6,-1,-6,1]
private theorem k336_14 : ClosedSkeleton12 w336_14 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket336 : List (List Int) := [w336_0,w336_1,w336_2,w336_3,w336_4,w336_5,w336_6,w336_7,w336_8,w336_9,w336_10,w336_11,w336_12,w336_13,w336_14]
private theorem cov336 : dfaShardWords suffix336 6 = bucket336 := by decide +kernel
theorem close336 (v : List Int) (hv : v ∈ dfaShardWords suffix336 6) : ClosedSkeleton12 v := by
  rw [cov336] at hv
  simp only [bucket336,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k336_0
  · exact hv.symm ▸ k336_1
  · exact hv.symm ▸ k336_2
  · exact hv.symm ▸ k336_3
  · exact hv.symm ▸ k336_4
  · exact hv.symm ▸ k336_5
  · exact hv.symm ▸ k336_6
  · exact hv.symm ▸ k336_7
  · exact hv.symm ▸ k336_8
  · exact hv.symm ▸ k336_9
  · exact hv.symm ▸ k336_10
  · exact hv.symm ▸ k336_11
  · exact hv.symm ▸ k336_12
  · exact hv.symm ▸ k336_13
  · exact hv.symm ▸ k336_14
#print axioms close336
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix337 : List Int := [-6,1,-6,-1,-6,1]
private def w337_0 : List Int := [-1,-6,-1,-1,-1,-1,-6,1,-6,-1,-6,1]
private theorem k337_0 : ClosedSkeleton12 w337_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_1 : List Int := [-1,-1,-1,-6,-1,-1,-6,1,-6,-1,-6,1]
private theorem k337_1 : ClosedSkeleton12 w337_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_2 : List Int := [1,1,1,-6,-1,-1,-6,1,-6,-1,-6,1]
private theorem k337_2 : ClosedSkeleton12 w337_2 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w337_2 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w337_2 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_2 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_2 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_2 28 (by decide +kernel))
private def w337_3 : List Int := [-6,-6,-6,-1,-6,-1,-6,1,-6,-1,-6,1]
private theorem k337_3 : ClosedSkeleton12 w337_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_4 : List Int := [6,6,6,-1,-6,-1,-6,1,-6,-1,-6,1]
private theorem k337_4 : ClosedSkeleton12 w337_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_5 : List Int := [-6,-1,-6,-6,-6,-1,-6,1,-6,-1,-6,1]
private theorem k337_5 : ClosedSkeleton12 w337_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w337_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w337_5 28 (by decide +kernel))
private def w337_6 : List Int := [-6,-1,6,6,6,-1,-6,1,-6,-1,-6,1]
private theorem k337_6 : ClosedSkeleton12 w337_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_7 : List Int := [6,-1,-1,-1,6,1,-6,1,-6,-1,-6,1]
private theorem k337_7 : ClosedSkeleton12 w337_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_8 : List Int := [6,1,1,1,6,1,-6,1,-6,-1,-6,1]
private theorem k337_8 : ClosedSkeleton12 w337_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_9 : List Int := [-6,-1,-1,6,-1,-6,-6,1,-6,-1,-6,1]
private theorem k337_9 : ClosedSkeleton12 w337_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_10 : List Int := [-6,-1,-1,6,1,-6,-6,1,-6,-1,-6,1]
private theorem k337_10 : ClosedSkeleton12 w337_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_11 : List Int := [6,1,-6,-1,-6,-6,-6,1,-6,-1,-6,1]
private theorem k337_11 : ClosedSkeleton12 w337_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w337_12 : List Int := [6,6,1,-6,-6,-6,-6,1,-6,-1,-6,1]
private theorem k337_12 : ClosedSkeleton12 w337_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket337 : List (List Int) := [w337_0,w337_1,w337_2,w337_3,w337_4,w337_5,w337_6,w337_7,w337_8,w337_9,w337_10,w337_11,w337_12]
private theorem cov337 : dfaShardWords suffix337 6 = bucket337 := by decide +kernel
theorem close337 (v : List Int) (hv : v ∈ dfaShardWords suffix337 6) : ClosedSkeleton12 v := by
  rw [cov337] at hv
  simp only [bucket337,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k337_0
  · exact hv.symm ▸ k337_1
  · exact hv.symm ▸ k337_2
  · exact hv.symm ▸ k337_3
  · exact hv.symm ▸ k337_4
  · exact hv.symm ▸ k337_5
  · exact hv.symm ▸ k337_6
  · exact hv.symm ▸ k337_7
  · exact hv.symm ▸ k337_8
  · exact hv.symm ▸ k337_9
  · exact hv.symm ▸ k337_10
  · exact hv.symm ▸ k337_11
  · exact hv.symm ▸ k337_12
#print axioms close337
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix338 : List Int := [6,1,-6,-1,-6,1]
private def w338_0 : List Int := [-6,1,6,-1,-1,-1,6,1,-6,-1,-6,1]
private theorem k338_0 : ClosedSkeleton12 w338_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w338_1 : List Int := [6,6,1,6,-1,-1,6,1,-6,-1,-6,1]
private theorem k338_1 : ClosedSkeleton12 w338_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w338_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_1 28 (by decide +kernel))
private def w338_2 : List Int := [-1,-6,-1,-6,-6,-1,6,1,-6,-1,-6,1]
private theorem k338_2 : ClosedSkeleton12 w338_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w338_3 : List Int := [1,1,-6,-1,6,-1,6,1,-6,-1,-6,1]
private theorem k338_3 : ClosedSkeleton12 w338_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_3 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_3 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_3 28 (by decide +kernel))
private def w338_4 : List Int := [-6,1,6,1,1,1,6,1,-6,-1,-6,1]
private theorem k338_4 : ClosedSkeleton12 w338_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w338_5 : List Int := [6,6,1,6,1,1,6,1,-6,-1,-6,1]
private theorem k338_5 : ClosedSkeleton12 w338_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w338_5 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_5 28 (by decide +kernel))
private def w338_6 : List Int := [-1,-6,-1,-6,-6,1,6,1,-6,-1,-6,1]
private theorem k338_6 : ClosedSkeleton12 w338_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_6 28 (by decide +kernel))
private def w338_7 : List Int := [1,1,-6,-1,6,1,6,1,-6,-1,-6,1]
private theorem k338_7 : ClosedSkeleton12 w338_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w338_8 : List Int := [1,1,6,6,-1,6,6,1,-6,-1,-6,1]
private theorem k338_8 : ClosedSkeleton12 w338_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_8 28 (by decide +kernel))
private def w338_9 : List Int := [-1,6,6,1,1,6,6,1,-6,-1,-6,1]
private theorem k338_9 : ClosedSkeleton12 w338_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w338_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_9 28 (by decide +kernel))
private def w338_10 : List Int := [-6,-6,-6,-6,1,6,6,1,-6,-1,-6,1]
private theorem k338_10 : ClosedSkeleton12 w338_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w338_10 28 (by decide +kernel))
private def w338_11 : List Int := [6,1,-6,-1,6,6,6,1,-6,-1,-6,1]
private theorem k338_11 : ClosedSkeleton12 w338_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w338_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w338_11 28 (by decide +kernel))
def bucket338 : List (List Int) := [w338_0,w338_1,w338_2,w338_3,w338_4,w338_5,w338_6,w338_7,w338_8,w338_9,w338_10,w338_11]
private theorem cov338 : dfaShardWords suffix338 6 = bucket338 := by decide +kernel
theorem close338 (v : List Int) (hv : v ∈ dfaShardWords suffix338 6) : ClosedSkeleton12 v := by
  rw [cov338] at hv
  simp only [bucket338,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k338_0
  · exact hv.symm ▸ k338_1
  · exact hv.symm ▸ k338_2
  · exact hv.symm ▸ k338_3
  · exact hv.symm ▸ k338_4
  · exact hv.symm ▸ k338_5
  · exact hv.symm ▸ k338_6
  · exact hv.symm ▸ k338_7
  · exact hv.symm ▸ k338_8
  · exact hv.symm ▸ k338_9
  · exact hv.symm ▸ k338_10
  · exact hv.symm ▸ k338_11
#print axioms close338
end AK3.Cost13.Batch
