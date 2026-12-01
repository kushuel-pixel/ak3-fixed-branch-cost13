import AK3Cost13Selected
import AK3Cost13FifthPilot
import AK3FactorThirdLinkPrefix

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix383 : List Int := [-6,-6,-1,-6,-6,1]
private def w383_0 : List Int := [-6,-6,1,6,1,1,-6,-6,-1,-6,-6,1]
private theorem k383_0 : ClosedSkeleton12 w383_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_1 : List Int := [-1,6,-1,-6,-6,1,-6,-6,-1,-6,-6,1]
private theorem k383_1 : ClosedSkeleton12 w383_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_2 : List Int := [1,1,6,-1,6,1,-6,-6,-1,-6,-6,1]
private theorem k383_2 : ClosedSkeleton12 w383_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_3 : List Int := [1,6,6,-1,-1,-6,-6,-6,-1,-6,-6,1]
private theorem k383_3 : ClosedSkeleton12 w383_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_4 : List Int := [-1,-1,6,6,-1,-6,-6,-6,-1,-6,-6,1]
private theorem k383_4 : ClosedSkeleton12 w383_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_5 : List Int := [1,6,6,1,1,-6,-6,-6,-1,-6,-6,1]
private theorem k383_5 : ClosedSkeleton12 w383_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_6 : List Int := [-1,-1,6,6,1,-6,-6,-6,-1,-6,-6,1]
private theorem k383_6 : ClosedSkeleton12 w383_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_7 : List Int := [-6,-1,6,-1,-6,-6,-6,-6,-1,-6,-6,1]
private theorem k383_7 : ClosedSkeleton12 w383_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w383_8 : List Int := [1,-6,-6,-6,-6,-6,-6,-6,-1,-6,-6,1]
private theorem k383_8 : ClosedSkeleton12 w383_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket383 : List (List Int) := [w383_0,w383_1,w383_2,w383_3,w383_4,w383_5,w383_6,w383_7,w383_8]
private theorem cov383 : dfaShardWords suffix383 6 = bucket383 := by decide +kernel
theorem close383 (v : List Int) (hv : v ∈ dfaShardWords suffix383 6) : ClosedSkeleton12 v := by
  rw [cov383] at hv
  simp only [bucket383,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k383_0
  · exact hv.symm ▸ k383_1
  · exact hv.symm ▸ k383_2
  · exact hv.symm ▸ k383_3
  · exact hv.symm ▸ k383_4
  · exact hv.symm ▸ k383_5
  · exact hv.symm ▸ k383_6
  · exact hv.symm ▸ k383_7
  · exact hv.symm ▸ k383_8
#print axioms close383
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix384 : List Int := [-1,6,-1,-6,-6,1]
private def w384_0 : List Int := [-1,-1,-6,-6,-1,-1,-1,6,-1,-6,-6,1]
private theorem k384_0 : ClosedSkeleton12 w384_0 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_0 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_0 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_0 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_0 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_0 28 (by decide +kernel))
private def w384_1 : List Int := [-6,1,-6,-1,-6,-1,-1,6,-1,-6,-6,1]
private theorem k384_1 : ClosedSkeleton12 w384_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_2 : List Int := [6,1,-6,1,-6,-1,-1,6,-1,-6,-6,1]
private theorem k384_2 : ClosedSkeleton12 w384_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_3 : List Int := [-6,-1,-6,-1,6,-1,-1,6,-1,-6,-6,1]
private theorem k384_3 : ClosedSkeleton12 w384_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_4 : List Int := [-1,6,1,1,6,-1,-1,6,-1,-6,-6,1]
private theorem k384_4 : ClosedSkeleton12 w384_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_5 : List Int := [-1,6,-1,-6,-1,-6,-1,6,-1,-6,-6,1]
private theorem k384_5 : ClosedSkeleton12 w384_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_6 : List Int := [1,6,-1,6,-1,-6,-1,6,-1,-6,-6,1]
private theorem k384_6 : ClosedSkeleton12 w384_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_7 : List Int := [-1,-6,-1,-6,1,-6,-1,6,-1,-6,-6,1]
private theorem k384_7 : ClosedSkeleton12 w384_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_8 : List Int := [-6,1,6,6,1,-6,-1,6,-1,-6,-6,1]
private theorem k384_8 : ClosedSkeleton12 w384_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w384_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_8 28 (by decide +kernel))
private def w384_9 : List Int := [-6,-6,-1,-1,-6,-6,-1,6,-1,-6,-6,1]
private theorem k384_9 : ClosedSkeleton12 w384_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_10 : List Int := [6,-1,-6,-6,-1,6,-1,6,-1,-6,-6,1]
private theorem k384_10 : ClosedSkeleton12 w384_10 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_11 : List Int := [6,-1,6,6,-1,6,-1,6,-1,-6,-6,1]
private theorem k384_11 : ClosedSkeleton12 w384_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w384_12 : List Int := [6,1,1,1,1,6,-1,6,-1,-6,-6,1]
private theorem k384_12 : ClosedSkeleton12 w384_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w384_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w384_12 28 (by decide +kernel))
private def w384_13 : List Int := [-1,-6,1,-6,1,6,-1,6,-1,-6,-6,1]
private theorem k384_13 : ClosedSkeleton12 w384_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket384 : List (List Int) := [w384_0,w384_1,w384_2,w384_3,w384_4,w384_5,w384_6,w384_7,w384_8,w384_9,w384_10,w384_11,w384_12,w384_13]
private theorem cov384 : dfaShardWords suffix384 6 = bucket384 := by decide +kernel
theorem close384 (v : List Int) (hv : v ∈ dfaShardWords suffix384 6) : ClosedSkeleton12 v := by
  rw [cov384] at hv
  simp only [bucket384,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k384_0
  · exact hv.symm ▸ k384_1
  · exact hv.symm ▸ k384_2
  · exact hv.symm ▸ k384_3
  · exact hv.symm ▸ k384_4
  · exact hv.symm ▸ k384_5
  · exact hv.symm ▸ k384_6
  · exact hv.symm ▸ k384_7
  · exact hv.symm ▸ k384_8
  · exact hv.symm ▸ k384_9
  · exact hv.symm ▸ k384_10
  · exact hv.symm ▸ k384_11
  · exact hv.symm ▸ k384_12
  · exact hv.symm ▸ k384_13
#print axioms close384
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix385 : List Int := [1,6,-1,-6,-6,1]
private def w385_0 : List Int := [-1,-1,-6,-6,1,1,1,6,-1,-6,-6,1]
private theorem k385_0 : ClosedSkeleton12 w385_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_1 : List Int := [-6,1,-6,1,-6,1,1,6,-1,-6,-6,1]
private theorem k385_1 : ClosedSkeleton12 w385_1 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_2 : List Int := [-6,-6,1,-6,-6,1,1,6,-1,-6,-6,1]
private theorem k385_2 : ClosedSkeleton12 w385_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_3 : List Int := [6,-1,-6,-1,6,1,1,6,-1,-6,-6,1]
private theorem k385_3 : ClosedSkeleton12 w385_3 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_3 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_3 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_3 16 (by decide +kernel))
  · rw [h]
    right; left
    change testPairs (readPairs w385_3 22 gates3 roots3) links3 = false
    have hp : readPairs w385_3 22 gates3 roots3 = [(code 47,code 25),(code 38,code 58),(code 5,code 14),(code 29,code 59),(code 32,code 50),(code 17,code 58),(code 8,code 36),(code 58,code 35),(code 51,code 55),(code 49,code 11),(code 50,code 46),(code 54,code 35),(code 53,code 31),(code 35,code 38),(code 22,code 33),(code 9,code 41),(code 46,code 32),(code 21,code 38)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_3 28 (by decide +kernel))
private def w385_4 : List Int := [6,-1,6,-1,6,1,1,6,-1,-6,-6,1]
private theorem k385_4 : ClosedSkeleton12 w385_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_5 : List Int := [-1,-6,-1,-6,-1,-6,1,6,-1,-6,-6,1]
private theorem k385_5 : ClosedSkeleton12 w385_5 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_6 : List Int := [-6,1,6,6,-1,-6,1,6,-1,-6,-6,1]
private theorem k385_6 : ClosedSkeleton12 w385_6 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_6 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_6 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_6 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_6 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w385_6 28 (by decide +kernel))
private def w385_7 : List Int := [1,6,1,6,1,-6,1,6,-1,-6,-6,1]
private theorem k385_7 : ClosedSkeleton12 w385_7 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_8 : List Int := [6,1,6,6,1,-6,1,6,-1,-6,-6,1]
private theorem k385_8 : ClosedSkeleton12 w385_8 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_9 : List Int := [-1,-6,-6,-1,-6,-6,1,6,-1,-6,-6,1]
private theorem k385_9 : ClosedSkeleton12 w385_9 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w385_9 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_9 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_9 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_9 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_9 28 (by decide +kernel))
private def w385_10 : List Int := [-6,-1,6,6,-1,6,1,6,-1,-6,-6,1]
private theorem k385_10 : ClosedSkeleton12 w385_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inr (Or.inl (product_tag_reject_sound (readPairs w385_10 4 gates3 roots3) links3 (by decide +kernel)))
  · rw [h]
    exact Or.inl (rejects_sound w385_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w385_10 28 (by decide +kernel))
private def w385_11 : List Int := [1,1,6,1,1,6,1,6,-1,-6,-6,1]
private theorem k385_11 : ClosedSkeleton12 w385_11 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_12 : List Int := [-1,6,1,-6,1,6,1,6,-1,-6,-6,1]
private theorem k385_12 : ClosedSkeleton12 w385_12 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w385_13 : List Int := [-1,6,1,6,1,6,1,6,-1,-6,-6,1]
private theorem k385_13 : ClosedSkeleton12 w385_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket385 : List (List Int) := [w385_0,w385_1,w385_2,w385_3,w385_4,w385_5,w385_6,w385_7,w385_8,w385_9,w385_10,w385_11,w385_12,w385_13]
private theorem cov385 : dfaShardWords suffix385 6 = bucket385 := by decide +kernel
theorem close385 (v : List Int) (hv : v ∈ dfaShardWords suffix385 6) : ClosedSkeleton12 v := by
  rw [cov385] at hv
  simp only [bucket385,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k385_0
  · exact hv.symm ▸ k385_1
  · exact hv.symm ▸ k385_2
  · exact hv.symm ▸ k385_3
  · exact hv.symm ▸ k385_4
  · exact hv.symm ▸ k385_5
  · exact hv.symm ▸ k385_6
  · exact hv.symm ▸ k385_7
  · exact hv.symm ▸ k385_8
  · exact hv.symm ▸ k385_9
  · exact hv.symm ▸ k385_10
  · exact hv.symm ▸ k385_11
  · exact hv.symm ▸ k385_12
  · exact hv.symm ▸ k385_13
#print axioms close385
end AK3.Cost13.Batch

namespace AK3.Cost13.Batch
open AK3.FactorBridge AK3.FactorBridge.PSLSeven
open AK3.FactorLower.Shortlist AK3.FactorWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def suffix386 : List Int := [6,6,-1,-6,-6,1]
private def w386_0 : List Int := [-1,-6,-6,-6,1,1,6,6,-1,-6,-6,1]
private theorem k386_0 : ClosedSkeleton12 w386_0 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_1 : List Int := [6,6,-1,6,1,1,6,6,-1,-6,-6,1]
private theorem k386_1 : ClosedSkeleton12 w386_1 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w386_1 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_1 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_1 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_1 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_1 28 (by decide +kernel))
private def w386_2 : List Int := [-1,6,6,6,1,1,6,6,-1,-6,-6,1]
private theorem k386_2 : ClosedSkeleton12 w386_2 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_3 : List Int := [6,-1,-1,-1,-6,1,6,6,-1,-6,-6,1]
private theorem k386_3 : ClosedSkeleton12 w386_3 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_4 : List Int := [6,1,1,1,-6,1,6,6,-1,-6,-6,1]
private theorem k386_4 : ClosedSkeleton12 w386_4 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_5 : List Int := [-1,-6,1,-6,-6,1,6,6,-1,-6,-6,1]
private theorem k386_5 : ClosedSkeleton12 w386_5 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    right; left
    change testPairs (readPairs w386_5 4 gates3 roots3) links3 = false
    have hp : readPairs w386_5 4 gates3 roots3 = [(code 6,code 8),(code 47,code 11),(code 52,code 39),(code 12,code 22),(code 28,code 47),(code 54,code 20),(code 28,code 53),(code 8,code 41),(code 10,code 19),(code 3,code 5),(code 37,code 8),(code 21,code 56),(code 37,code 47),(code 53,code 59),(code 2,code 4),(code 27,code 51),(code 6,code 53),(code 17,code 45)] := by decide +kernel
    rw [hp] <;> decide +kernel
  · rw [h]
    exact Or.inl (rejects_sound w386_5 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_5 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_5 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_5 28 (by decide +kernel))
private def w386_6 : List Int := [-6,-1,-1,-1,6,1,6,6,-1,-6,-6,1]
private theorem k386_6 : ClosedSkeleton12 w386_6 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_7 : List Int := [-6,1,1,1,6,1,6,6,-1,-6,-6,1]
private theorem k386_7 : ClosedSkeleton12 w386_7 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w386_7 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_7 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_7 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_7 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_7 28 (by decide +kernel))
private def w386_8 : List Int := [1,1,-6,1,6,1,6,6,-1,-6,-6,1]
private theorem k386_8 : ClosedSkeleton12 w386_8 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w386_8 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_8 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_8 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_8 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_8 28 (by decide +kernel))
private def w386_9 : List Int := [1,6,6,-1,-1,6,6,6,-1,-6,-6,1]
private theorem k386_9 : ClosedSkeleton12 w386_9 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
private def w386_10 : List Int := [-1,-1,6,6,-1,6,6,6,-1,-6,-6,1]
private theorem k386_10 : ClosedSkeleton12 w386_10 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (rejects_sound w386_10 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_10 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_10 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_10 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_10 28 (by decide +kernel))
private def w386_11 : List Int := [1,6,6,1,1,6,6,6,-1,-6,-6,1]
private theorem k386_11 : ClosedSkeleton12 w386_11 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_11 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_11 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_11 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_11 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_11 28 (by decide +kernel))
private def w386_12 : List Int := [-1,-1,6,6,1,6,6,6,-1,-6,-6,1]
private theorem k386_12 : ClosedSkeleton12 w386_12 := by
  right
  intro r hr
  have bound := r.isLt
  have he : r.val = 4 ∨ r.val = 10 ∨ r.val = 16 ∨ r.val = 22 ∨ r.val = 28 := by omega
  rcases he with h|h|h|h|h
  · rw [h]
    exact Or.inl (fastLinkRejects_sound w386_12 4 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_12 10 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_12 16 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_12 22 (by decide +kernel))
  · rw [h]
    exact Or.inl (rejects_sound w386_12 28 (by decide +kernel))
private def w386_13 : List Int := [6,1,6,-1,6,6,6,6,-1,-6,-6,1]
private theorem k386_13 : ClosedSkeleton12 w386_13 := by
  exact Or.inl ⟨by decide +kernel, by decide +kernel⟩
def bucket386 : List (List Int) := [w386_0,w386_1,w386_2,w386_3,w386_4,w386_5,w386_6,w386_7,w386_8,w386_9,w386_10,w386_11,w386_12,w386_13]
private theorem cov386 : dfaShardWords suffix386 6 = bucket386 := by decide +kernel
theorem close386 (v : List Int) (hv : v ∈ dfaShardWords suffix386 6) : ClosedSkeleton12 v := by
  rw [cov386] at hv
  simp only [bucket386,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv
  · exact hv.symm ▸ k386_0
  · exact hv.symm ▸ k386_1
  · exact hv.symm ▸ k386_2
  · exact hv.symm ▸ k386_3
  · exact hv.symm ▸ k386_4
  · exact hv.symm ▸ k386_5
  · exact hv.symm ▸ k386_6
  · exact hv.symm ▸ k386_7
  · exact hv.symm ▸ k386_8
  · exact hv.symm ▸ k386_9
  · exact hv.symm ▸ k386_10
  · exact hv.symm ▸ k386_11
  · exact hv.symm ▸ k386_12
  · exact hv.symm ▸ k386_13
#print axioms close386
end AK3.Cost13.Batch
