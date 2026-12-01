import AK3FactorBridgeCodeTrace
namespace AK3.FactorBridge
open AK3.FactorWitness AK3.FactorLower AK3.FactorLower.Shortlist
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 1300000

def firstLinkAction : Nat := (links0[0]?.getD (0,0,0)).2.2
private theorem links0_exact : links0 = [(0,2,firstLinkAction),(1,3,firstLinkAction)] := by decide +kernel

private def testConjTable (a : Code) : Bool :=
  let g := rawAct (aidx 3)
  let res := slot firstLinkAction a.val
  decide (res < 60) &&
    (List.finRange 5).all (fun t => p (code res) t == g.1 (p a (g.2 t)))

private theorem checkedConjTable : (List.finRange 60).all testConjTable = true := by decide +kernel

theorem firstLinkSlot (a b : Code) (h : decode b = act 3 * decode a * (act 3)⁻¹) :
    slot firstLinkAction a.val = b.val := by
  have hc := List.all_eq_true.mp checkedConjTable a (List.mem_finRange a)
  simp only [testConjTable,Bool.and_eq_true,decide_eq_true_eq] at hc
  have ht : decode (code (slot firstLinkAction a.val)) = act 3 * decode a * (act 3)⁻¹ := by
    apply Equiv.ext
    intro t
    change p (code (slot firstLinkAction a.val)) t = (rawAct (aidx 3)).1 (p a ((rawAct (aidx 3)).2 t))
    exact beq_iff_eq.mp (List.all_eq_true.mp hc.2 t (List.mem_finRange t))
  have hh := congrArg Fin.val (decode_inj (ht.trans h.symm))
  have he : (code (slot firstLinkAction a.val)).val = slot firstLinkAction a.val :=
    Nat.mod_eq_of_lt hc.1
  exact he.symm.trans hh

theorem check_first_links (ps : List (Code × Code)) (a b c d : Code)
    (wclosed : walkValue ps a = a) (ph : phases ps a = [a,b,c,d])
    (ac : decode c = act 3 * decode a * (act 3)⁻¹)
    (bd : decode d = act 3 * decode b * (act 3)⁻¹) :
    testPairs ps links0 = true := by
  have proof := trace_result ps a 0 0 (by decide)
  have term : (trace ps a 0 0).1 = a := proof.1.trans wclosed
  have ha := proof.2 0 a (by rw [ph]; rfl)
  have hb := proof.2 1 b (by rw [ph]; rfl)
  have hc := proof.2 2 c (by rw [ph]; rfl)
  have hd := proof.2 3 d (by rw [ph]; rfl)
  simp only [Nat.zero_add] at ha hb hc hd
  have traceok : checkStart ps links0 a = true := by
    unfold checkStart
    dsimp only
    rw [links0_exact]
    simp only [term,beq_self_eq_true,Bool.true_and,List.all_cons,List.all_nil,Bool.and_true,
      ha,hb,hc,hd,firstLinkSlot a c ac,firstLinkSlot b d bd]
  have valcode (x : Code) : code x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have ht (x : Code) : x.val ∈ List.range 60 := List.mem_range.mpr x.isLt
  unfold testPairs
  simp only [Bool.and_eq_true]
  constructor
  · apply List.any_eq_true.mpr
    refine ⟨(packedOps.inv a).val,ht _,?_⟩
    rw [valcode,walk_closed_product ps a wclosed]
    exact beq_self_eq_true _
  · apply List.any_eq_true.mpr
    exact ⟨a.val,ht _,by simpa only [valcode] using traceok⟩

#print axioms check_first_links
end
end AK3.FactorBridge
